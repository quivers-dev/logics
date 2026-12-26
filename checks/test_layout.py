"""Check README install fences and changelog headings against the manifests.

Run with ``python -m pytest -q checks/test_layout.py`` at the workspace root.
The checks read the workspace and member manifests and the Markdown files and
import no member.
"""

import re
import tomllib
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent

FENCE = re.compile(r"^```(?:sh|bash|console)\n(.*?)^```", re.MULTILINE | re.DOTALL)
INSTALL = re.compile(r"pip install '?quivers(?:\[[^\]]*\])?([<>=!~][^'\s]*)'?")
FLOOR = re.compile(r"^>=\s*(\d+)\.(\d+)(?:\.(\d+))?$")
CATEGORIES = ["Added", "Changed", "Deprecated", "Removed", "Fixed", "Security"]
MENTION = re.compile(r"Quivers (?:>=\s*)?(\d+\.\d+(?:\.\d+)?)")
RELEASED = re.compile(r"^## \[(\d+)\.(\d+)\.(\d+)\] - \d{4}-\d{2}-\d{2}$")


def members() -> list[str]:
    """List the member directories that the workspace manifest names.

    Returns
    -------
    list[str]
        The member paths relative to the workspace root, in manifest order.
    """
    manifest = tomllib.loads((ROOT / "qvr-workspace.toml").read_text())
    return list(manifest["workspace"]["members"])


def floor(specifier: str) -> tuple[int, int, int]:
    """Read the version floor of a ``>=X.Y[.Z]`` specifier.

    Parameters
    ----------
    specifier
        A version specifier such as ``>=0.91``.

    Returns
    -------
    tuple[int, int, int]
        The floor as a version triple, with a missing patch read as zero.

    Raises
    ------
    ValueError
        If the specifier is not a single lower bound.
    """
    match = FLOOR.match(specifier.strip())
    if match is None:
        raise ValueError(f"not a single lower bound: {specifier!r}")
    major, minor, patch = match.groups()
    return int(major), int(minor), int(patch or 0)


def manifest_floor(member: str) -> tuple[int, int, int]:
    """Read the Quivers floor that a member manifest declares.

    Parameters
    ----------
    member
        The member path relative to the workspace root.

    Returns
    -------
    tuple[int, int, int]
        The floor of the manifest's ``quivers`` field.
    """
    manifest = tomllib.loads((ROOT / member / "qvr.toml").read_text())
    return floor(manifest["package"]["quivers"])


def fence_specifiers(readme: Path) -> list[str]:
    """List the Quivers specifiers of the install commands in shell fences.

    Parameters
    ----------
    readme
        The Markdown file to read.

    Returns
    -------
    list[str]
        The specifier of each ``pip install quivers`` command, in file order.
    """
    found = []
    for body in FENCE.findall(readme.read_text()):
        found.extend(INSTALL.findall(body))
    return found


@pytest.mark.parametrize("member", members())
def test_member_install_fence_matches_manifest(member: str) -> None:
    """Every install fence of a member README, if any, installs the manifest's floor.

    Parameters
    ----------
    member
        The member path relative to the workspace root.
    """
    specifiers = fence_specifiers(ROOT / member / "README.md")
    expected = manifest_floor(member)
    for specifier in specifiers:
        assert floor(specifier) == expected, (member, specifier, expected)


def test_workspace_install_fence_admits_every_member() -> None:
    """The workspace README installs the highest floor of its members."""
    specifiers = fence_specifiers(ROOT / "README.md")
    assert specifiers, "README.md has no install fence"
    expected = max(manifest_floor(member) for member in members())
    for specifier in specifiers:
        assert floor(specifier) == expected, (specifier, expected)


def mentioned_floors(readme: Path) -> list[str]:
    """List the Quivers versions that the text of a README names.

    A version is named in a sentence (``Quivers >=0.98``, ``Quivers 0.98 or later``,
    ``Quivers 0.98.0``) or by an install command anywhere in the file, in or out of a fence.

    Parameters
    ----------
    readme
        The Markdown file to read.

    Returns
    -------
    list[str]
        Each named version as a ``>=X.Y[.Z]`` specifier, in file order.
    """
    text = readme.read_text()
    return [f">={version}" for version in MENTION.findall(text)] + INSTALL.findall(text)


@pytest.mark.parametrize("member", members())
def test_member_readme_names_the_manifest_floor(member: str) -> None:
    """Every Quivers version that a member README names is the manifest's floor.

    Parameters
    ----------
    member
        The member path relative to the workspace root.
    """
    expected = manifest_floor(member)
    for specifier in mentioned_floors(ROOT / member / "README.md"):
        assert floor(specifier) == expected, (member, specifier, expected)


def test_workspace_readme_names_the_highest_floor() -> None:
    """Every Quivers version that the workspace README names is the highest member floor."""
    expected = max(manifest_floor(member) for member in members())
    for specifier in mentioned_floors(ROOT / "README.md"):
        assert floor(specifier) == expected, (specifier, expected)


def manifest_version(member: str) -> str:
    """Read the package version that a member manifest declares.

    Parameters
    ----------
    member
        The member path relative to the workspace root.

    Returns
    -------
    str
        The manifest's ``version`` field.
    """
    manifest = tomllib.loads((ROOT / member / "qvr.toml").read_text())
    return str(manifest["package"]["version"])


def changelog_problems(path: Path, current: str | None) -> list[str]:
    """List the departures of a changelog from the required headings.

    A workspace changelog (``current`` is ``None``) opens its sections with
    ``## [Unreleased]``. A member changelog opens them with the manifest
    version, ``## [X.Y.Z] - Unreleased`` or ``## [X.Y.Z] - YYYY-MM-DD``. Every
    later version is ``## [X.Y.Z] - YYYY-MM-DD``, newest first, a final
    ``## Lineage`` is optional, and bullets sit under the category headings in
    their fixed order.

    Parameters
    ----------
    path
        The changelog to read.
    current
        The member's manifest version, or ``None`` for the workspace.

    Returns
    -------
    list[str]
        A description of each departure; empty when the headings conform.
    """
    lines = path.read_text().splitlines()
    problems = []
    if not lines or lines[0] != "# Changelog":
        problems.append("does not start with '# Changelog'")
    sections = [i for i, line in enumerate(lines) if line.startswith("## ")]
    if not sections:
        return problems + ["has no section"]
    note = [line for line in lines[1 : sections[0]] if line.strip()]
    if not note or any(line.startswith("#") for line in note):
        problems.append("has no format note before the first section")
    first = lines[sections[0]]
    if current is None:
        if first != "## [Unreleased]":
            problems.append(f"first section {first!r} is not '## [Unreleased]'")
        later = sections[1:]
    else:
        opening = (f"## [{current}] - Unreleased", f"## [{current}] - ")
        if first != opening[0] and not (first.startswith(opening[1]) and RELEASED.match(first)):
            problems.append(f"first section {first!r} does not name version {current}")
        later = sections[1:]
    versions = []
    if current is not None:
        versions.append(tuple(int(part) for part in current.split(".")))
    for index in later:
        heading = lines[index]
        if heading == "## Lineage":
            if index != sections[-1]:
                problems.append("Lineage is not the last section")
            continue
        match = RELEASED.match(heading)
        if match is None:
            problems.append(f"malformed or undated version heading {heading!r}")
            continue
        version = tuple(int(part) for part in match.groups())
        if versions and version >= versions[-1]:
            problems.append(f"version heading out of order {heading!r}")
        versions.append(version)
    for start, stop in zip(sections, [*sections[1:], len(lines)]):
        if lines[start] == "## Lineage":
            continue
        rank = -1
        categorized = False
        for line in lines[start + 1 : stop]:
            if line.startswith("### "):
                name = line[4:]
                categorized = True
                if name not in CATEGORIES:
                    problems.append(f"unknown category {line!r}")
                elif CATEGORIES.index(name) <= rank:
                    problems.append(f"category out of order {line!r}")
                else:
                    rank = CATEGORIES.index(name)
            elif line.startswith("- ") and not categorized:
                problems.append(f"bullet without a category under {lines[start]!r}")
                break
    return problems


def test_changelog_problems_reject_wrong_headings(tmp_path: Path) -> None:
    """The heading rules reject an unbracketed, undated or misordered changelog.

    Parameters
    ----------
    tmp_path
        A directory for the sample changelogs.
    """
    sample = tmp_path / "CHANGELOG.md"
    sample.write_text("# Changelog\n\nNote.\n\n## 0.1.0\n\n- Add a thing.\n")
    assert len(changelog_problems(sample, "0.1.0")) == 2
    sample.write_text("# Changelog\n\nNote.\n\n## [0.2.0] - Unreleased\n\n### Fixed\n\n- A.\n\n### Added\n\n- B.\n\n## [0.3.0] - 2026-01-02\n")
    assert len(changelog_problems(sample, "0.2.0")) == 2
    sample.write_text("# Changelog\n\nNote.\n\n## [0.1.0] - Unreleased\n\n### Added\n\n- A.\n")
    assert changelog_problems(sample, "0.1.0") == []
    assert changelog_problems(sample, None) != []


@pytest.mark.parametrize("member", [None, *members()])
def test_changelog_headings(member: str | None) -> None:
    """Each changelog has the required heading order and categories.

    Parameters
    ----------
    member
        The member path relative to the workspace root, or ``None`` for the
        workspace changelog.
    """
    if member is None:
        assert changelog_problems(ROOT / "CHANGELOG.md", None) == []
    else:
        assert changelog_problems(ROOT / member / "CHANGELOG.md", manifest_version(member)) == []

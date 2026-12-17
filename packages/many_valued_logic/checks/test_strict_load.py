"""Load the package strictly, and check that a false algebra is refused.

The strict loader checks generic functor bodies and the laws of a signature
at every assignment of a finite family; the command-line runner does not.
"""

from pathlib import Path

import pytest
from quivers.dsl import load

_PACKAGE = Path(__file__).resolve().parents[1]
_ROOTS = tuple(sorted(str(p) for p in _PACKAGE.parent.iterdir() if (p / "qvr.toml").is_file()))
_MODULES = sorted(_PACKAGE.glob("many_valued_logic*.qvr.md")) + sorted(_PACKAGE.glob("many_valued_logic/**/*.qvr.md"))


@pytest.mark.parametrize("path", _MODULES, ids=lambda p: p.name)
def test_module_loads_strictly(path: Path) -> None:
    load(str(path), roots=_ROOTS)


def test_weak_kleene_is_not_a_de_morgan_algebra() -> None:
    with pytest.raises(Exception) as refusal:
        load(str(Path(__file__).with_name("weak_kleene_de_morgan.qvr")), roots=_ROOTS)
    message = str(refusal.value)
    assert "absorption" in message
    assert "many_valued_logic:False" in message
    assert "many_valued_logic:Undefined" in message

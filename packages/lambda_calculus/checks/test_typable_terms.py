"""Count the closed, constant-free, bare terms of each size that have a simple type.

A term is built from de Bruijn variables, bare abstractions, applications,
pairs, the two projections and the unit element. Its size is its number of
constructors. The script enumerates the terms of each size whose variables are
all bound, and decides typability with its own first-order unifier over the
arrow, product, and unit types. The counts are an independent reference for the
exhaustive test in `lambda_calculus.typing`, and the test below compares them
with the counts that test states.

Run it with `python -m pytest -q checks` from the package directory.
"""

import re
from collections.abc import Iterator
from functools import cache
from pathlib import Path

_TYPING = Path(__file__).resolve().parents[1] / "src" / "lambda_calculus" / "typing.qvr.md"
_STATED = re.compile(r"expect exhaustive\((\d+)\) == \((\d+), (\d+), true\)")

Term = tuple
Type = tuple


@cache
def terms(size: int, depth: int) -> tuple[Term, ...]:
    """Return every term of the given size whose free indices are below `depth`.

    Parameters
    ----------
    size : int
        The number of constructors of each term.
    depth : int
        The number of binders that enclose the term.

    Returns
    -------
    tuple[Term, ...]
        The terms, as nested tuples.
    """
    found: list[Term] = []
    if size == 1:
        found.extend(("var", i) for i in range(depth))
        found.append(("star",))
        return tuple(found)
    found.extend(("lam", body) for body in terms(size - 1, depth + 1))
    found.extend(("fst", p) for p in terms(size - 1, depth))
    found.extend(("snd", p) for p in terms(size - 1, depth))
    for left in range(1, size - 1):
        right = size - 1 - left
        for a in terms(left, depth):
            for b in terms(right, depth):
                found.append(("app", a, b))
                found.append(("pair", a, b))
    return tuple(found)


class Clash(Exception):
    """Two types cannot be made equal."""


def walk(t: Type, s: dict[int, Type]) -> Type:
    """Follow the bindings of `s` from the outermost constructor of `t`.

    Parameters
    ----------
    t : Type
        A type.
    s : dict[int, Type]
        Bindings of unknowns.

    Returns
    -------
    Type
        The type with its outermost unknown replaced while it is bound.
    """
    while t[0] == "meta" and t[1] in s:
        t = s[t[1]]
    return t


def occurs(n: int, t: Type, s: dict[int, Type]) -> bool:
    """Return whether the unknown `n` occurs in `t` under `s`.

    Parameters
    ----------
    n : int
        The unknown.
    t : Type
        A type.
    s : dict[int, Type]
        Bindings of unknowns.

    Returns
    -------
    bool
        Whether `n` occurs.
    """
    t = walk(t, s)
    if t[0] == "meta":
        return t[1] == n
    return any(occurs(n, part, s) for part in t[1:])


def unify(a: Type, b: Type, s: dict[int, Type]) -> None:
    """Extend `s` so that `a` and `b` are equal.

    Parameters
    ----------
    a, b : Type
        The two types.
    s : dict[int, Type]
        Bindings of unknowns, extended in place.

    Raises
    ------
    Clash
        When no extension makes the types equal.
    """
    a, b = walk(a, s), walk(b, s)
    if a[0] == "meta" and b[0] == "meta" and a[1] == b[1]:
        return
    if a[0] == "meta":
        if occurs(a[1], b, s):
            raise Clash
        s[a[1]] = b
        return
    if b[0] == "meta":
        unify(b, a, s)
        return
    if a[0] != b[0]:
        raise Clash
    for x, y in zip(a[1:], b[1:], strict=True):
        unify(x, y, s)


def typable(t: Term) -> bool:
    """Return whether a closed term has a simple type.

    Parameters
    ----------
    t : Term
        A closed term.

    Returns
    -------
    bool
        Whether inference succeeds.
    """
    counter = iter(range(10**9))
    s: dict[int, Type] = {}

    def fresh() -> Type:
        return ("meta", next(counter))

    def infer(ctx: list[Type], u: Term) -> Type:
        kind = u[0]
        if kind == "var":
            return ctx[u[1]]
        if kind == "star":
            return ("unit",)
        if kind == "lam":
            x = fresh()
            return ("arrow", x, infer([x, *ctx], u[1]))
        if kind == "app":
            f = infer(ctx, u[1])
            a = infer(ctx, u[2])
            r = fresh()
            unify(f, ("arrow", a, r), s)
            return r
        if kind == "pair":
            return ("product", infer(ctx, u[1]), infer(ctx, u[2]))
        left, right = fresh(), fresh()
        unify(infer(ctx, u[1]), ("product", left, right), s)
        return left if kind == "fst" else right

    try:
        infer([], t)
    except Clash:
        return False
    return True


def counts(largest: int) -> Iterator[tuple[int, int, int]]:
    """Yield each size with its numbers of closed terms and of typable ones.

    Parameters
    ----------
    largest : int
        The largest size.

    Yields
    ------
    tuple[int, int, int]
        The size, the number of closed terms and the number of typable terms.
    """
    for size in range(1, largest + 1):
        everything = terms(size, 0)
        yield size, len(everything), sum(typable(t) for t in everything)


def test_counts_agree_with_the_exhaustive_test() -> None:
    source = _TYPING.read_text(encoding="utf-8")
    stated = tuple(tuple(int(group) for group in found.groups()) for found in _STATED.finditer(source))
    assert stated, f"no `expect exhaustive(...)` line in {_TYPING}"
    assert tuple(size for size, _, _ in stated) == tuple(range(1, len(stated) + 1))
    assert tuple(counts(len(stated))) == stated

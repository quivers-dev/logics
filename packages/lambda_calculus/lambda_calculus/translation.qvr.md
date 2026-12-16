# Translating lambda terms

A grammar derivation can return a term of
[`std.syntax.lambda`](https://quivers.dev/reference/stdlib/syntax/lambda.qvr/).
`from_lambda` translates this term to the representation in
[`lambda_calculus`](https://github.com/quivers-dev/semantics/blob/main/packages/lambda_calculus/lambda_calculus.qvr.md), where it can be normalized with
an analysis's own reductions. Both representations use de Bruijn indices,
so the translation preserves each variable index, including in the body
of an abstraction and the continuation of a monadic bind.

The table gives the translation for each node. The translation applies
recursively to every term argument and preserves the order of arguments.

| Lambda node | Meaning node |
| --- | --- |
| `Lambda.Term.var(i)` | `Variable(i)` |
| `Const(name, type)` | `con(name)` |
| `Lam(body)`, `Fst(pair)`, `Snd(pair)`, `Return(value)` | `unary` with the operator `lam`, `fst`, `snd`, or `ret` |
| `App(f, x)`, `Pair(a, b)`, `Bind(m, body)` | `binary` with the operator `app`, `pair`, or `bind` |

```qvr
import std.data as D
import std.syntax.lambda as L
import lambda_calculus as M

#! Translate a lambda term into the term language of meaning.
export define from_lambda(term : L.Lambda.Term) : M.Term !{} =
    case term
        L.Lambda.Term.var(index) =>
            return M.Variable(index)
        L.Const(name, _) =>
            return M.con(name)
        L.Lam(scope) =>
            let body <- from_lambda(scope)
            return M.unary("lam", body)
        L.App(function, argument) =>
            let left <- from_lambda(function)
            let right <- from_lambda(argument)
            return M.binary("app", left, right)
        L.Pair(first, second) =>
            let left <- from_lambda(first)
            let right <- from_lambda(second)
            return M.binary("pair", left, right)
        L.Fst(pair) =>
            let body <- from_lambda(pair)
            return M.unary("fst", body)
        L.Snd(pair) =>
            let body <- from_lambda(pair)
            return M.unary("snd", body)
        L.Return(value) =>
            let body <- from_lambda(value)
            return M.unary("ret", body)
        L.Bind(computation, continuation) =>
            let left <- from_lambda(computation)
            let right <- from_lambda(continuation)
            return M.binary("bind", left, right)
```

## The partial inverse

A constant in `meaning` carries its name, so `to_lambda` takes a function
that assigns a type to each constant name. Passing the result back through
`from_lambda` recovers the original meaning term. A round trip beginning
with a lambda term recovers its constant annotations if the function
assigns each name its original type. The inverse returns `None` for
exact numbers, negative variable indices, and operators outside the table,
including when such a node occurs inside a larger term.

```qvr
#! Translate a meaning term in the lambda fragment, with types for its constants.
export define to_lambda(constant_type : String -> L.Lambda.Type !{}, term : M.Term) : D.Option[L.Lambda.Term] !{} =
    case term
        M.Variable(index) =>
            if index >= 0 then
                return D.Some(L.Lambda.Term.var(index))
            else
                return D.None
        M.con(name) =>
            let annotation <- constant_type(name)
            return D.Some(L.Const(name, annotation))
        M.unary("lam", body) =>
            rebuild_unary(constant_type, body, value -> L.Lam(value))
        M.unary("fst", body) =>
            rebuild_unary(constant_type, body, value -> L.Fst(value))
        M.unary("snd", body) =>
            rebuild_unary(constant_type, body, value -> L.Snd(value))
        M.unary("ret", body) =>
            rebuild_unary(constant_type, body, value -> L.Return(value))
        M.binary("app", left, right) =>
            rebuild_binary(constant_type, left, right, pair -> L.App(pair[0], pair[1]))
        M.binary("pair", left, right) =>
            rebuild_binary(constant_type, left, right, pair -> L.Pair(pair[0], pair[1]))
        M.binary("bind", left, right) =>
            rebuild_binary(constant_type, left, right, pair -> L.Bind(pair[0], pair[1]))
        _ =>
            return D.None

define rebuild_unary(constant_type : String -> L.Lambda.Type !{}, body : M.Term, build : L.Lambda.Term -> L.Lambda.Term !{}) : D.Option[L.Lambda.Term] !{} =
    let translated <- to_lambda(constant_type, body)
    case translated
        D.None =>
            return D.None
        D.Some(value) =>
            let result <- build(value)
            return D.Some(result)

define rebuild_binary(constant_type : String -> L.Lambda.Type !{}, left : M.Term, right : M.Term, build : L.Lambda.Term * L.Lambda.Term -> L.Lambda.Term !{}) : D.Option[L.Lambda.Term] !{} =
    let first <- to_lambda(constant_type, left)
    case first
        D.None =>
            return D.None
        D.Some(a) =>
            let second <- to_lambda(constant_type, right)
            case second
                D.None =>
                    return D.None
                D.Some(b) =>
                    let result <- build(a, b)
                    return D.Some(result)
```

## Examples

Inside the continuation of
$lambda x. eta x mathbin{>!!>!!=} lambda y. etalangle x,y
angle$,
$x$ has index 1 and $y$ has index 0. Translating the term in either
direction preserves these indices. Normalizing a translated application
also agrees with reducing it in the original syntax.

```qvr
define entity_type(name : String) : L.Lambda.Type !{} =
    return L.Base("e")

define scoped_lambda() : L.Lambda.Term !{} =
    let outer = L.Lambda.Term.var(1)
    let inner = L.Lambda.Term.var(0)
    return L.Lam(L.Bind(L.Return(inner), L.Return(L.Pair(outer, inner))))

define scoped_meaning() : M.Term !{} =
    let outer = M.Variable(1)
    let inner = M.Variable(0)
    let pair = M.binary("pair", outer, inner)
    return M.unary("lam", M.binary("bind", M.unary("ret", inner), M.unary("ret", pair)))

define project_jo() : L.Lambda.Term !{} =
    let jo = L.Const("jo", L.Base("e"))
    let bo = L.Const("bo", L.Base("e"))
    let body = L.Snd(L.Pair(L.Fst(L.Pair(jo, bo)), L.Lambda.Term.var(0)))
    return L.App(L.Lam(body), jo)

define projection_agrees() : Bool !{} =
    let term <- project_jo()
    let translated <- from_lambda(term)
    let normal <- M.beta_normal(translated)
    let reduced <- L.Lambda.Term.normalize(term)
    let target <- from_lambda(reduced)
    M.equal(normal, target)
```

```qvr example
expect from_lambda(scoped_lambda()) == scoped_meaning()
expect to_lambda(entity_type, scoped_meaning()) == D.Some(scoped_lambda())
expect to_lambda(entity_type, from_lambda(project_jo())) == D.Some(project_jo())
expect projection_agrees()
expect to_lambda(entity_type, M.Variable(3)) == D.Some(L.Lambda.Term.var(3))
expect to_lambda(entity_type, M.Variable(-1)) == D.None
expect to_lambda(entity_type, M.Number(1, 2)) == D.None
expect to_lambda(entity_type, M.unary("lam", M.binary("lookup", M.con("x"), M.Variable(0)))) == D.None
```

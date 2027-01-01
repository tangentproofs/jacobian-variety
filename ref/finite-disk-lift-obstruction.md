# Finite disk lifts: obstruction for issue #228

Status: mathematical counterexample argument, not a Lean formalization.
The theorem `polygon4g_quotient_path_finite_lift_subdivision` remains
unproved. This note does not replace its statement or supply a proof.

## A continuous path with no finite disk-lift subdivision

It suffices to take `g = 0` in the theorem, so the quotient is
`Polygon4g 1`. Write `Q` for `Polygon4g.mk 1`. Let

- `p = boundaryParam 1 0 (1/2)`, with complex value `exp(pi * I / 4)`;
- `q = boundaryParam 1 2 (1/2)`, with complex value `exp(5 * pi * I / 4)`.

These are distinct unit-circle points, and `SideGen.a_pair` gives
`Q p = Q q`. Interior disk points have singleton quotient fibres, as
proved by `polygon4g_mk_eq_of_norm_lt_one`.

On `[0,1]`, define the continuous real function

```
h(0) = 0
h(t) = t * sin(1/t)  (t > 0).
```

Define a quotient path by

```
sigma(t) = Q ((1 - |h(t)|) * p)  if h(t) >= 0,
sigma(t) = Q ((1 - |h(t)|) * q)  if h(t) <= 0.
```

Here scalar multiplication refers to the complex representatives,
regarded as elements of the closed disk. The two formulas agree when
`h(t) = 0`. Each formula is continuous, and the two closed subsets
`{h >= 0}` and `{h <= 0}` cover the interval, so closed pasting proves
continuity, including at zero. The usual homeomorphism between `[0,1]`
and `stdSimplex R (Fin 2)` gives the simplex required by the theorem.

At every parameter with `h(t) != 0`, the representative lies strictly
inside the disk and is therefore the unique possible value of any lift.
Along positive-sign parameters tending to zero, these representatives
tend to `p`. Along negative-sign parameters tending to zero, they tend
to `q`. Thus no continuous disk lift exists on any interval `[0,b]`
with `b > 0`.

## Arbitrary sub-simplex maps do not avoid the obstruction

`SingularOneSimplexSubdivisionData` only imposes endpoint conditions;
its maps need not be affine or monotone. The same counterexample still
applies.

Identify the simplex with `[0,1]`, with vertex 0 corresponding to 0.
The finitely many successive endpoint values start at 0 and end at 1.
Choose the first positive endpoint. Its piece is a continuous map
`u : [0,1] -> [0,1]` with `u(0) = 0` and `u(1) = b > 0`.
Let `r` be the last zero of `u`, which exists by compactness and is
strictly less than 1. Then `u(s) > 0` for `r < s <= 1`.

In every right neighborhood of `r`, the intermediate value theorem
implies that `u` takes all sufficiently small positive values. Among
these are values where `h` is positive and values where it is negative.
Consequently there are two sequences of parameters tending to `r`
whose forced disk representatives tend respectively to `p` and `q`.
A continuous lift of `sigma o u` would have both limits at `r`, which
is impossible in the Hausdorff disk since `p != q`.

Thus even the endpoint-only subdivision definition cannot provide the
claimed lift package. Adjacent-endpoint repair cannot remedy failure
of continuity inside a single piece.

## Remaining work

Formalize the counterexample independently of the unproved theorem.
The proposed compactness proof also needs correction: surface charts
at glued edges do not provide sections into the original closed disk.
To recover the downstream homology result, develop a homotopy or
chain-boundary comparison with suitable replacement paths, rather than
requiring exact projection of restrictions of every continuous path.
Any such redesign must preserve the final public theorem statements
and prove the comparison; it is not a proof of the present lifting leaf.

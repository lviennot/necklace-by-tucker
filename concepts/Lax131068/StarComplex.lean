import Mathlib.Data.ZMod.Defs

/-!
---
title: The complex K of products of paths of a star
type: definition
---
Let *n* ≥ 1 and *p* ≥ 2 be integers. Let *R* be the star with centre *o*
and *p* paths of length *n* starting from *o*, indexed by ℤ_*p*. For
1 ≤ *k* ≤ *n*, the vertex at distance *k* from *o* on the path *r* is
written (*k*, *r*). The vertices (*n*, *r*) are the ends of *R*.

A *cell* is a finite sequence of *factors*, each of them being a vertex
(*k*, *r*) of *R* other than *o*, or an edge of *R*. Its dimension is the
number of factors that are edges. A *facet* of a cell is obtained by
replacing one edge by one of its two ends, or by removing this edge if the
chosen end is the centre *o*. Let *K* consist of the cells having at least
one factor that is an end (*n*, *r*) of *R*. A facet of a cell of *K* is a
cell of *K*. The group ℤ_*p* acts on cells by shifting the indices of the
paths: *a* sends (*k*, *r*) to (*k*, *r* + *a*), and the edges accordingly.
No cell of *K* is fixed by a nonzero *a*.

For a fixed bound *N* on the number of factors, these are the cells of the
complex used in Section 3.2 of F. Meunier, *Simplotopal maps and necklace
splitting*, Discrete Mathematics 323 (2014), except that the factors equal
to *o* are omitted here. A cell of Meunier's complex is a product of exactly
*N* vertices or edges of *R*, and two of them that differ only in the
positions of the factors *o* give the same sequence.

# Formalization notes

A path is indexed by `r : ZMod p`. The factor `edge k r` is the edge of the
path `r` between the vertices at distances `k` and `k + 1` from the centre.
Distances are natural numbers, and `Factor.IsIn n` says that a factor
belongs to the star with paths of length `n`.
-/

namespace Lax131068.StarComplex

/-- A factor of a cell: a vertex other than the centre, or an edge. -/
inductive Factor (p : ℕ) : Type
  /-- The vertex at distance `k` from the centre on the path `r`. -/
  | vertex (k : ℕ) (r : ZMod p)
  /-- The edge of the path `r` between the distances `k` and `k + 1`. -/
  | edge (k : ℕ) (r : ZMod p)

/-- A cell is a finite sequence of factors. -/
abbrev Cell (p : ℕ) : Type := List (Factor p)

variable {p : ℕ}

/-- The factor belongs to the star with paths of length `n`. -/
def Factor.IsIn (n : ℕ) : Factor p → Prop
  | vertex k _ => 1 ≤ k ∧ k ≤ n
  | edge k _ => k < n

/-- The path `r` of a factor becomes the path `r + a`. -/
def Factor.shift (a : ZMod p) : Factor p → Factor p
  | vertex k r => vertex k (r + a)
  | edge k r => edge k (r + a)

/-- The action of `a : ZMod p` on cells. -/
def shift (a : ZMod p) (c : Cell p) : Cell p := c.map (Factor.shift a)

/-- The vertex at distance `k` on the path `r`, as a sequence of at most one
factor: the centre, for `k = 0`, is omitted. -/
def point (k : ℕ) (r : ZMod p) : Cell p :=
  if k = 0 then [] else [.vertex k r]

/-- `f` is a facet of `c`: an edge of `c` is replaced by one of its ends. -/
def IsFacet (f c : Cell p) : Prop :=
  ∃ (u v : Cell p) (k : ℕ) (r : ZMod p), c = u ++ [.edge k r] ++ v ∧
    (f = u ++ point k r ++ v ∨ f = u ++ point (k + 1) r ++ v)

/-- The cells of `K` with at most `N` factors, for paths of length `n`: some
factor is the end of a path. -/
def InK (n N : ℕ) (c : Cell p) : Prop :=
  (∀ x ∈ c, x.IsIn n) ∧ (∃ r, Factor.vertex n r ∈ c) ∧ c.length ≤ N

end Lax131068.StarComplex

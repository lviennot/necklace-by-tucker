import Lax131068.StarComplex

/-!
---
title: A Tucker lemma for ℤ_p
type: theorem
---
Let *p* ≥ 2, *n* ≥ 1 and *M* be integers, and consider the cells of *K*
with at most *M* + 1 factors; their dimension is at most *M*, since each
cell of *K* has a factor that is the end of a path, a vertex. Give each of
these cells a label (*m*(*c*), *ρ*(*c*)) in ℤ_*p* × {0, …, *M* − 1}, such
that *m* is equivariant: *m*(*a* · *c*) = *m*(*c*) + *a* for *a* in ℤ_*p*.
Then some cell *c* has a facet *f* such that *m*(*f*) ≠ *m*(*c*) and
*ρ*(*f*) ≥ *ρ*(*c*).

This is a combinatorial form, for the complex *K*, of Dold's theorem, which
says that there is no equivariant map from a sufficiently connected space
to a space of smaller dimension on which ℤ_*p* acts freely. Indeed, if the
conclusion fails even for the faces *f* of *c*, and not only for its
facets, the labels define an equivariant simplicial map from the
barycentric subdivision of *K*, of dimension *M*, to the join of *M* copies
of ℤ_*p*, of dimension *M* − 1.

The integer *p* need not be prime. For *p* = 2 the statement is close to
Tucker's lemma. Other versions of Tucker's lemma for ℤ_*p* are Lemma 5.3 of
G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial
proofs*, Inventiones Mathematicae 147 (2002), Theorem 2 of F. Meunier, *A
ℤ_q-Fan theorem*, technical report (2006), for labellings in
ℤ_*q* × {1, …, *m*} of the vertices of equivariant triangulations and *q*
odd, Theorem 5.4 of B. Hanke, R. Sanyal, C. Schultz and G. M. Ziegler,
*Combinatorial Stokes formulas via minimal resolutions*, Journal of
Combinatorial Theory, Series A 116 (2009),
and Theorem 3.3 of F. Meunier, *Simplotopal maps and necklace splitting*,
Discrete Mathematics 323 (2014), which is about vertex maps of a complex
similar to *K*.

# Formalization notes

The labels `m` and `ρ` are defined on all sequences, but only their values
on the cells of *K* with at most `M + 1` factors matter: the hypotheses are
restricted to them, and the facet `f` is one of them as well as `c`.
-/

namespace Lax131068.ZpTucker

open Lax131068.StarComplex

/-- A Tucker lemma for `ℤ_p`. -/
axiom zp_tucker (p n M : ℕ) (hp : 2 ≤ p) (hn : 0 < n)
    (m : Cell p → ZMod p) (ρ : Cell p → ℕ)
    (hm : ∀ c, InK n (M + 1) c → ∀ a, m (shift a c) = m c + a)
    (hρ : ∀ c, InK n (M + 1) c → ρ c < M) :
    ∃ c f, InK n (M + 1) c ∧ IsFacet f c ∧ m f ≠ m c ∧ ρ c ≤ ρ f

end Lax131068.ZpTucker

import Lax131068.Necklace

/-!
---
title: The necklace splitting theorem
type: theorem
---
Let *q* ≥ 1. Every open necklace with beads of *t* types, the number of
beads of each type being a multiple of *q*, can be cut at *t*(*q* − 1)
places at most, and the resulting intervals distributed among *q* thieves,
so that each thief receives the same number of beads of each type.

This is the first part of Theorem 1.1 of N. Alon, *Splitting necklaces*,
Advances in Mathematics 63 (1987). The second part of that theorem, which
says that the number *t*(*q* − 1) is best possible, is not considered here.
For *q* = 2 the theorem is due to C. H. Goldberg and D. B. West, *Bisection
of circle colorings*, SIAM Journal on Algebraic and Discrete Methods 6
(1985); see also N. Alon and D. B. West, *The Borsuk–Ulam theorem and
bisection of necklaces*, Proceedings of the American Mathematical Society 98
(1986), Proposition 2.1.
-/

namespace Lax131068.NecklaceSplitting

open Lax131068.Necklace

/-- The necklace splitting theorem (Alon 1987, Theorem 1.1). -/
axiom necklace_splitting (n t q : ℕ) (hq : 0 < q) (c : Fin n → Fin t)
    (hc : ∀ i, q ∣ beads c i) :
    ∃ a : Fin n → Fin q, cuts a ≤ t * (q - 1) ∧ IsFair c a

end Lax131068.NecklaceSplitting

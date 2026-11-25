import Mathlib.Data.Nat.Prime.Defs
import Lax131068.Necklace

/-!
---
title: Splitting necklaces among a prime number of thieves
type: theorem
---
Let *p* be a prime number. Every open necklace with beads of *t* types, the
number of beads of each type being a multiple of *p*, has a fair division
among *p* thieves with at most *t*(*p* − 1) cuts.

For *p* odd, this is the discrete counterpart of Proposition 3.1 of N. Alon,
*Splitting necklaces*, Advances in Mathematics 63 (1987). For *p* = 2 it is
due to C. H. Goldberg and D. B. West, *Bisection of circle colorings*, SIAM
Journal on Algebraic and Discrete Methods 6 (1985); see also N. Alon and
D. B. West, *The Borsuk–Ulam theorem and bisection of necklaces*,
Proceedings of the American Mathematical Society 98 (1986), Proposition 2.1.
-/

namespace Lax131068.PrimeSplitting

open Lax131068.Necklace

/-- The splitting of necklaces among a prime number of thieves. -/
axiom splittable_prime (t p : ℕ) (hp : p.Prime) : Splittable t p

end Lax131068.PrimeSplitting

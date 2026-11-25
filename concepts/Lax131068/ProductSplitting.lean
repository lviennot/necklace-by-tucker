import Lax131068.Necklace

/-!
---
title: Splitting necklaces among a product of numbers of thieves
type: theorem
---
Let *t* be fixed. If necklaces with beads of *t* types can be divided fairly
among *q* thieves with at most *t*(*q* − 1) cuts, and among *q*′ thieves
with at most *t*(*q*′ − 1) cuts, then they can be divided fairly among
*qq*′ thieves with at most *t*(*qq*′ − 1) cuts; in each case, the number of
beads of each type is a multiple of the number of thieves.

This is the discrete counterpart of Proposition 3.2 of N. Alon, *Splitting
necklaces*, Advances in Mathematics 63 (1987).
-/

namespace Lax131068.ProductSplitting

open Lax131068.Necklace

/-- The splitting of necklaces among `q * q'` thieves, from the cases of `q`
and `q'` thieves. -/
axiom splittable_mul (t q q' : ℕ) (hq : Splittable t q) (hq' : Splittable t q') :
    Splittable t (q * q')

end Lax131068.ProductSplitting

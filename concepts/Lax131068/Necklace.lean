import Mathlib.Data.Fintype.Prod

/-!
---
title: Necklaces and their fair splittings
type: definition
---
An open necklace consists of *n* beads in a row, each of one of *t* types.
It is divided among *q* thieves by giving each bead to one of them; a *cut*
is needed between two consecutive beads that are given to different
thieves. The division is *fair* if each thief receives the same number of
beads of each type.

The pair (*t*, *q*) is *splittable* if every necklace with beads of *t*
types, the number of beads of each type being a multiple of *q*, has a fair
division among *q* thieves with at most *t*(*q* − 1) cuts.

A fair division with *s* cuts is what is called a *q*-splitting of size *s*
in N. Alon, *Splitting necklaces*, Advances in Mathematics 63 (1987),
Section 1: the necklace is partitioned into *q* parts consisting of *s* + 1
intervals in all, after merging the consecutive intervals given to the same
thief.

# Formalization notes

The beads are the elements `0, …, n - 1` of `Fin n`. A necklace is a
function `c : Fin n → Fin t` giving the types, and a division is a function
`a : Fin n → Fin q` giving the thieves.
-/

namespace Lax131068.Necklace

variable {n t q : ℕ}

/-- The number of cuts of a division: the pairs of consecutive beads given
to different thieves. -/
def cuts (a : Fin n → Fin q) : ℕ :=
  (Finset.univ.filter fun b : Fin n × Fin n =>
    b.1.val + 1 = b.2.val ∧ a b.1 ≠ a b.2).card

/-- The number of beads of type `i` of the necklace `c`. -/
def beads (c : Fin n → Fin t) (i : Fin t) : ℕ :=
  (Finset.univ.filter fun b => c b = i).card

/-- The number of beads of type `i` given to the thief `j`. -/
def share (c : Fin n → Fin t) (a : Fin n → Fin q) (i : Fin t) (j : Fin q) : ℕ :=
  (Finset.univ.filter fun b => c b = i ∧ a b = j).card

/-- Each of the `q` thieves receives one `q`-th of the beads of each type. -/
def IsFair (c : Fin n → Fin t) (a : Fin n → Fin q) : Prop :=
  ∀ i j, q * share c a i j = beads c i

/-- Every necklace with beads of `t` types, with a multiple of `q` beads of
each type, has a fair division among `q` thieves with at most `t (q - 1)`
cuts. -/
def Splittable (t q : ℕ) : Prop :=
  ∀ (n : ℕ) (c : Fin n → Fin t), (∀ i, q ∣ beads c i) →
    ∃ a : Fin n → Fin q, cuts a ≤ t * (q - 1) ∧ IsFair c a

end Lax131068.Necklace

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Chains with coefficients in `ZMod p`

A chain on a type `α` is a finitely supported function `α →₀ ZMod p`, a formal linear
combination of elements of `α`. An action `sh` of `ZMod p` on `α` acts on the chains, and
`sigma sh d` is the map `σ_d` of the paper: the sum over the orbit for `d` even, and the
difference `ν - id` for `d` odd, where `ν` is the action of `1`.
-/

namespace Lax131068Proofs.Chains

open Finset

variable {p : ℕ} {α β : Type*}

/-- The action of `a` on the chains, extended linearly from `sh a`. -/
noncomputable def actG (sh : ZMod p → α → α) (a : ZMod p) :
    (α →₀ ZMod p) →ₗ[ZMod p] (α →₀ ZMod p) :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (sh a)

/-- `sh` is an action of `ZMod p`. -/
structure IsAct (sh : ZMod p → α → α) : Prop where
  add : ∀ a b x, sh (a + b) x = sh b (sh a x)

/-- The action on the chains composes as the action on `α`. -/
theorem actG_actG {sh : ZMod p → α → α} (hs : IsAct sh) (a b : ZMod p) (x : α →₀ ZMod p) :
    actG sh b (actG sh a x) = actG sh (a + b) x := by
  simp only [actG, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext y
  exact (hs.add a b y).symm

variable [NeZero p]

/-- The map `σ_d` of the paper: the sum over the orbit for `d` even, the difference
`ν - id` for `d` odd. -/
noncomputable def sigma (sh : ZMod p → α → α) (d : ℕ) :
    (α →₀ ZMod p) →ₗ[ZMod p] (α →₀ ZMod p) :=
  if d % 2 = 0 then ∑ a : ZMod p, actG sh a else actG sh 1 - LinearMap.id

/-- For `d` even, `σ_d` is the sum over the orbit. -/
theorem sigma_eq_orbit (sh : ZMod p → α → α) {d : ℕ} (h : d % 2 = 0) :
    sigma sh d = ∑ a : ZMod p, actG sh a := by
  unfold sigma; rw [if_pos h]

/-- For `d` odd, `σ_d` is `ν - id`. -/
theorem sigma_eq_diff (sh : ZMod p → α → α) {d : ℕ} (h : d % 2 = 1) :
    sigma sh d = actG sh 1 - LinearMap.id := by
  unfold sigma; rw [if_neg (by omega)]

/-- The sum over the orbit is invariant under the action, on the left. -/
theorem actG_sum {sh : ZMod p → α → α} (hs : IsAct sh) (b : ZMod p) (x : α →₀ ZMod p) :
    actG sh b (∑ a : ZMod p, actG sh a x) = ∑ a : ZMod p, actG sh a x := by
  rw [map_sum]
  simp only [actG_actG hs]
  exact Fintype.sum_equiv (Equiv.addRight b) _ _ (fun _ => rfl)

/-- The sum over the orbit is invariant under the action, on the right. -/
theorem sum_actG {sh : ZMod p → α → α} (hs : IsAct sh) (b : ZMod p) (x : α →₀ ZMod p) :
    ∑ a : ZMod p, actG sh a (actG sh b x) = ∑ a : ZMod p, actG sh a x := by
  simp only [actG_actG hs]
  exact Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun _ => rfl)

/-- `D N = 0`, with `N` the sum over the orbit and `D = ν - id`. -/
theorem diff_orbit {sh : ZMod p → α → α} (hs : IsAct sh) (x : α →₀ ZMod p) :
    (actG sh 1 - LinearMap.id : (α →₀ ZMod p) →ₗ[ZMod p] (α →₀ ZMod p))
      ((∑ a : ZMod p, actG sh a) x) = 0 := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply, actG_sum hs, sub_self]

/-- `N D = 0`, with `N` the sum over the orbit and `D = ν - id`. -/
theorem orbit_diff {sh : ZMod p → α → α} (hs : IsAct sh) (x : α →₀ ZMod p) :
    (∑ a : ZMod p, actG sh a)
      ((actG sh 1 - LinearMap.id : (α →₀ ZMod p) →ₗ[ZMod p] (α →₀ ZMod p)) x) = 0 := by
  rw [LinearMap.sub_apply, map_sub, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.sum_apply, sum_actG hs,
    sub_self]

theorem sigma_add_two (sh : ZMod p → α → α) (d : ℕ) : sigma sh (d + 2) = sigma sh d := by
  unfold sigma
  rw [show (d + 2) % 2 = d % 2 by omega]

/-- The sum over the orbit and the difference compose to `0`: `σ_{d+1} σ_d = 0`
(Lemma "Chains on cells" (b), and on sequences). -/
theorem sigma_succ_sigma {sh : ZMod p → α → α} (hs : IsAct sh) (d : ℕ) (x : α →₀ ZMod p) :
    sigma sh (d + 1) (sigma sh d x) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · rw [sigma_eq_diff sh (d := d + 1) (by omega), sigma_eq_orbit sh h]
    exact diff_orbit hs x
  · rw [sigma_eq_orbit sh (d := d + 1) (by omega), sigma_eq_diff sh h]
    exact orbit_diff hs x

/-- A linear map that commutes with the action commutes with `σ_d` (Lemma "Chains on
cells" (b), and on sequences). -/
theorem sigma_comm {shα : ZMod p → α → α} {shβ : ZMod p → β → β}
    (f : (α →₀ ZMod p) →ₗ[ZMod p] (β →₀ ZMod p))
    (hf : ∀ a x, f (actG shα a x) = actG shβ a (f x)) (d : ℕ) (x : α →₀ ZMod p) :
    f (sigma shα d x) = sigma shβ d (f x) := by
  unfold sigma
  split_ifs
  · simp [LinearMap.sum_apply, map_sum, hf]
  · simp [hf]

/-- A fixed point is killed by `σ_d`: the sum over its orbit is `p` times itself. For the
empty cell, this is `σ_d 1 = 0` (Lemma "Chains on cells" (c)). -/
theorem sigma_fixed {sh : ZMod p → α → α} (d : ℕ) (x : α) (hx : ∀ a, sh a x = x)
    (c : ZMod p) : sigma sh d (Finsupp.single x c) = 0 := by
  have hfix : ∀ a, actG sh a (Finsupp.single x c) = Finsupp.single x c := by
    intro a
    simp [actG, Finsupp.mapDomain_single, hx]
  unfold sigma
  split_ifs
  · rw [LinearMap.sum_apply]
    simp only [hfix, Finset.sum_const, Finset.card_univ, ZMod.card]
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  · simp [hfix]

end Lax131068Proofs.Chains

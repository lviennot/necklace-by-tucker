import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cochains on sequences of elements of `ZMod p`

The bar complex of `ZMod p` with coefficients in `ZMod p`: a cochain of
dimension `d` is a function on the sequences of length `d + 1`. The
coboundary `delta`, the action `sh` of `ZMod p`, the difference and the norm
`act`, the normalized cochains `Nml`, and a primitive `prim` for `act`.
-/

namespace Lax131068Proofs.Cochains

open Finset

variable {p : ℕ}

/-! ## Linear functionals -/

/-- Linear functionals on functions. -/
def IsLin {X : Type*} (O : (X → ZMod p) → ZMod p) : Prop :=
  ∀ (a : ZMod p) (u v : X → ZMod p), O (fun x => a * u x + v x) = a * O u + O v

section Lin

variable {X : Type*} {O : (X → ZMod p) → ZMod p}

theorem IsLin.sub (hO : IsLin O) (u v : X → ZMod p) :
    O (fun x => u x - v x) = O u - O v := by
  have h := hO (-1) v u
  have e : (fun x => -1 * v x + u x) = (fun x => u x - v x) := by funext x; ring
  rw [e] at h; rw [h]; ring

theorem IsLin.zero (hO : IsLin O) : O (fun _ => 0) = 0 := by
  have h := hO.sub (fun _ => 0) (fun _ => 0)
  simp only [sub_self] at h; exact h

theorem IsLin.sum (hO : IsLin O) {ι : Type*} (s : Finset ι) (U : ι → X → ZMod p) :
    O (fun x => ∑ i ∈ s, U i x) = ∑ i ∈ s, O (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hO.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    have h := hO 1 (U i) (fun x => ∑ j ∈ s, U j x)
    simp only [one_mul] at h
    simp only [Finset.sum_insert hi]; exact h

end Lin

/-! ## The coboundary -/

/-- The coboundary: the alternating sum of the values on the sequences minus one element. -/
def delta : (List (ZMod p) → ZMod p) → List (ZMod p) → ZMod p
  | _, [] => 0
  | u, x :: s => u s - delta (fun l => u (x :: l)) s

/-- The coboundary of `u` on `s` only depends on the values of `u` on the sequences one
element shorter. -/
theorem eq_delta {u v : List (ZMod p) → ZMod p} {s : List (ZMod p)}
    (h : ∀ l : List (ZMod p), l.length + 1 = s.length → u l = v l) : delta u s = delta v s := by
  induction s generalizing u v with
  | nil => rfl
  | cons x s ih =>
    simp only [delta]
    rw [h s (by simp), ih (fun l hl => h (x :: l) (by simp [hl]))]

theorem lin_delta (s : List (ZMod p)) : IsLin (fun u => delta u s) := by
  induction s with
  | nil => intro a u v; simp [delta]
  | cons x s ih =>
    intro a u v
    have h := ih a (fun l => u (x :: l)) (fun l => v (x :: l))
    simp only at h
    simp only [delta]; rw [h]; ring

/-- The coboundary of a coboundary vanishes. -/
theorem deltaK (u : List (ZMod p) → ZMod p) (s : List (ZMod p)) : delta (delta u) s = 0 := by
  induction s generalizing u with
  | nil => rfl
  | cons x s ih =>
    show delta u s - delta (fun l => u l - delta (fun l' => u (x :: l')) l) s = 0
    rw [(lin_delta s).sub, ih]; ring

/-! ## The action of `ZMod p` -/

/-- The action of `ZMod p` on sequences. -/
def sh (k : ZMod p) (s : List (ZMod p)) : List (ZMod p) := s.map (· + k)

theorem sh_cons (k x : ZMod p) (s : List (ZMod p)) : sh k (x :: s) = (x + k) :: sh k s := rfl

@[simp] theorem length_sh (k : ZMod p) (s : List (ZMod p)) : (sh k s).length = s.length := by
  simp [sh]

/-- The coboundary commutes with the action. -/
theorem delta_sh (u : List (ZMod p) → ZMod p) (k : ZMod p) (s : List (ZMod p)) :
    delta u (sh k s) = delta (fun l => u (sh k l)) s := by
  induction s generalizing u with
  | nil => rfl
  | cons x s ih =>
    show u (sh k s) - delta (fun l => u ((x + k) :: l)) (sh k s) =
      u (sh k s) - delta (fun l => u (sh k (x :: l))) s
    rw [ih]; rfl

theorem sh0 (s : List (ZMod p)) : sh 0 s = s := by simp [sh]

theorem shD (k1 k2 : ZMod p) (s : List (ZMod p)) : sh k1 (sh k2 s) = sh (k2 + k1) s := by
  simp [sh, Function.comp_def, add_assoc]

/-! ## Normalized cochains -/

/-- Cochains of dimension `d` that vanish on the sequences with two equal consecutive
elements. -/
def Nml (d : ℕ) (u : List (ZMod p) → ZMod p) : Prop :=
  ∀ (a : List (ZMod p)) (x : ZMod p) (b : List (ZMod p)),
    a.length + b.length + 1 = d → u (a ++ x :: x :: b) = 0

theorem nml_cons {d : ℕ} {u : List (ZMod p) → ZMod p} (x : ZMod p) (hu : Nml (d + 1) u) :
    Nml d (fun l => u (x :: l)) := by
  intro a y b hab
  exact hu (x :: a) y b (by simp; omega)

/-- The coboundary of a normalized cochain is normalized. -/
theorem nml_delta {d : ℕ} {u : List (ZMod p) → ZMod p} (hu : Nml d u) :
    Nml (d + 1) (delta u) := by
  intro a
  induction a generalizing d u with
  | nil =>
    intro x b hb
    show u (x :: b) - (u (x :: b) - delta (fun l => u (x :: x :: l)) b) = 0
    have e : delta (fun l => u (x :: x :: l)) b = delta (fun _ => 0) b :=
      eq_delta fun l hl => hu [] x l (by simp at hb ⊢; omega)
    rw [e, (lin_delta b).zero]; ring
  | cons y a ih =>
    intro x b hb
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨a.length + b.length, by simp at hb; omega⟩
    show u (a ++ x :: x :: b) - delta (fun l => u (y :: l)) (a ++ x :: x :: b) = 0
    rw [hu a x b (by simp at hb; omega), ih (nml_cons y hu) x b (by simp at hb; omega)]
    ring

theorem nml_sh {d : ℕ} {u : List (ZMod p) → ZMod p} (k : ZMod p) (hu : Nml d u) :
    Nml d (fun s => u (sh k s)) := by
  intro a x b hab
  have e : sh k (a ++ x :: x :: b) = sh k a ++ (x + k) :: (x + k) :: sh k b := by
    simp [sh]
  simp only [e]
  exact hu _ _ _ (by simpa using hab)

variable [NeZero p]

/-- The difference in odd dimension, the norm in even dimension. -/
def act (d : ℕ) (u : List (ZMod p) → ZMod p) (s : List (ZMod p)) : ZMod p :=
  if d % 2 = 1 then u (sh 1 s) - u s else ∑ k : ZMod p, u (sh k s)

theorem act_odd {d : ℕ} (hd : d % 2 = 1) (u : List (ZMod p) → ZMod p) :
    act d u = fun s => u (sh 1 s) - u s := by
  funext s; simp [act, hd]

theorem act_even {d : ℕ} (hd : d % 2 = 0) (u : List (ZMod p) → ZMod p) :
    act d u = fun s => ∑ k : ZMod p, u (sh k s) := by
  funext s; simp [act, hd]

theorem act_add_two (d : ℕ) (u : List (ZMod p) → ZMod p) : act (d + 1 + 1) u = act d u := by
  funext s
  have : (d + 1 + 1) % 2 = d % 2 := by omega
  simp only [act, this]

theorem eq_act {d : ℕ} {u v : List (ZMod p) → ZMod p} {s : List (ZMod p)}
    (h : ∀ l : List (ZMod p), l.length = s.length → u l = v l) : act d u s = act d v s := by
  unfold act
  split_ifs
  · rw [h _ (by simp), h _ rfl]
  · exact Finset.sum_congr rfl fun k _ => h _ (by simp)

theorem lin_act (d : ℕ) (s : List (ZMod p)) : IsLin (fun u => act d u s) := by
  intro a u v
  unfold act
  split_ifs
  · ring
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]

/-- `act d` commutes with the coboundary. -/
theorem act_delta (d : ℕ) (u : List (ZMod p) → ZMod p) (s : List (ZMod p)) :
    act d (delta u) s = delta (act d u) s := by
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · rw [act_even hd, act_even hd]
    simp only
    rw [(lin_delta s).sum]
    exact Finset.sum_congr rfl fun k _ => delta_sh u k s
  · rw [act_odd hd, act_odd hd]
    simp only
    rw [(lin_delta s).sub, delta_sh]

/-- The norm and the difference compose to `0`. -/
theorem actK (d : ℕ) (u : List (ZMod p) → ZMod p) (s : List (ZMod p)) :
    act d (act (d + 1) u) s = 0 := by
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · rw [act_even hd, act_odd (by omega)]
    simp only
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simp only [shD]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun k => u (sh k s))
  · rw [act_odd hd, act_even (by omega)]
    simp only
    rw [sub_eq_zero]
    simp only [shD]
    exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun k => u (sh k s))

theorem nml_act {d : ℕ} {u : List (ZMod p) → ZMod p} (hu : Nml d u) : Nml d (act d u) := by
  intro a x b hab
  unfold act
  split_ifs
  · have h1 := nml_sh 1 hu a x b hab
    simp only at h1
    rw [h1, hu a x b hab, sub_zero]
  · exact Finset.sum_eq_zero fun k _ => nml_sh k hu a x b hab

/-! ## A primitive for `act` -/

/-- A primitive of `u` for `act d`. -/
def prim (d : ℕ) (u : List (ZMod p) → ZMod p) (s : List (ZMod p)) : ZMod p :=
  if d % 2 = 1 then
    ∑ i ∈ univ.filter (fun i : ZMod p => i.val < (s.headD 0).val), u (sh (i - s.headD 0) s)
  else if s.headD 0 = 0 then u s else 0

theorem nml_prim {d : ℕ} {u : List (ZMod p) → ZMod p} (hu : Nml d u) : Nml d (prim d u) := by
  intro a x b hab
  unfold prim
  split_ifs
  · exact Finset.sum_eq_zero fun i _ => nml_sh _ hu a x b hab
  · exact hu a x b hab
  · rfl

/-- The sum of `U i` over `i.val < h.val + 1` adds `U h` to the sum over `i.val < h.val`. -/
theorem sum_lt_succ (U : ZMod p → ZMod p) (h : ZMod p) :
    ∑ i ∈ univ.filter (fun i : ZMod p => i.val < h.val + 1), U i =
      ∑ i ∈ univ.filter (fun i : ZMod p => i.val < h.val), U i + U h := by
  have e : univ.filter (fun i : ZMod p => i.val < h.val + 1) =
      insert h (univ.filter (fun i : ZMod p => i.val < h.val)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact Or.inr hi
      · exact Or.inl (ZMod.val_injective p hi)
    · rintro (rfl | hi) <;> omega
  rw [e, Finset.sum_insert (by simp), add_comm]

/-- `prim d u` is a primitive of `u` for `act d`, when `act (d + 1) u` vanishes on the orbit
of `s`. -/
theorem primK (d : ℕ) (u : List (ZMod p) → ZMod p) (s : List (ZMod p)) (hs : s ≠ [])
    (hu : ∀ k, act (d + 1) u (sh k s) = 0) : act d (prim d u) s = u s := by
  obtain ⟨h, s', rfl⟩ : ∃ h s', s = h :: s' := by
    cases s with
    | nil => exact absurd rfl hs
    | cons h s' => exact ⟨h, s', rfl⟩
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · -- even dimension: `u` is invariant, and `prim d u` is `u` on the sequences starting by `0`
    have hu1 : ∀ k, u (sh 1 (sh k (h :: s'))) = u (sh k (h :: s')) := by
      intro k; have := hu k; rw [act_odd (by omega)] at this; exact sub_eq_zero.mp this
    have hnat : ∀ i : ℕ, u (sh (i : ZMod p) (h :: s')) = u (h :: s') := by
      intro i
      induction i with
      | zero => rw [Nat.cast_zero, sh0]
      | succ i ih => rw [Nat.cast_succ, ← shD, hu1, ih]
    have hconst : ∀ k : ZMod p, u (sh k (h :: s')) = u (h :: s') := by
      intro k; rw [← ZMod.natCast_zmod_val k]; exact hnat _
    have hp0 : ∀ k, prim d u (sh k (h :: s')) = if k = -h then u (h :: s') else 0 := by
      intro k
      unfold prim
      rw [if_neg (by omega)]
      split_ifs with e1 e2 e2
      · exact hconst k
      · exfalso; apply e2; simp only [sh_cons, List.headD_cons] at e1; linear_combination e1
      · exfalso; apply e1; rw [e2]; simp [sh_cons]
      · rfl
    rw [act_even hd]
    simp only [hp0]
    simp
  · -- odd dimension: the sum over `ZMod p` vanishes
    have hsum : ∑ j : ZMod p, u (sh j (h :: s')) = 0 := by
      have := hu 0; rw [act_even (by omega), sh0] at this; exact this
    set U : ZMod p → ZMod p := fun i => u (sh (i - h) (h :: s')) with hU
    have hUh : U h = u (h :: s') := by simp [hU, sub_self, sh0]
    have e1 : prim d u (sh 1 (h :: s')) =
        ∑ i ∈ univ.filter (fun i : ZMod p => i.val < (h + 1).val), U i := by
      have hh : (sh 1 (h :: s')).headD 0 = h + 1 := rfl
      rw [prim, if_pos hd, hh]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [shD]; simp only [hU]; congr 2; ring
    have e0 : prim d u (h :: s') = ∑ i ∈ univ.filter (fun i : ZMod p => i.val < h.val), U i := by
      simp [prim, hd, hU]
    rw [act_odd hd]
    simp only
    rw [e1, e0, ← hUh]
    have hval : (h + 1).val = (h.val + 1) % p := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    have hlt := ZMod.val_lt h
    rcases Nat.lt_or_ge (h.val + 1) p with hl | hl
    · rw [hval, Nat.mod_eq_of_lt hl, sum_lt_succ]; ring
    · have hp : h.val + 1 = p := by omega
      have hall : ∑ i ∈ univ.filter (fun i : ZMod p => i.val < h.val + 1), U i = 0 := by
        rw [Finset.filter_true_of_mem (fun i _ => by rw [hp]; exact ZMod.val_lt i)]
        rw [← hsum]
        exact Equiv.sum_comp (Equiv.subRight h) (fun j => u (sh j (h :: s')))
      rw [sum_lt_succ] at hall
      rw [hval, hp, Nat.mod_self]
      have hemp : univ.filter (fun i : ZMod p => i.val < 0) = ∅ := by ext i; simp
      rw [hemp, Finset.sum_empty]
      linear_combination -hall

end Lax131068Proofs.Cochains

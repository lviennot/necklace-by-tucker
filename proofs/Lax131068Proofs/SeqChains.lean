import Lax131068Proofs.Chains

/-!
# Chains on sequences of elements of `ZMod p`

Paragraph "Chains on sequences" of the proof of the Tucker lemma in the paper: the boundary,
the cones, the degenerate chains, and Lemma "Exactness".
-/

namespace Lax131068Proofs.SeqChains

open Finset Lax131068Proofs.Chains

variable {p : ℕ}

/-- The chains on sequences. -/
abbrev SChain (p : ℕ) : Type := List (ZMod p) →₀ ZMod p

/-- The action of `a` on sequences: `s + a`. -/
def shS (a : ZMod p) (s : List (ZMod p)) : List (ZMod p) := s.map (· + a)

/-- Shifting twice is shifting by the sum. -/
theorem shS_shS (a b : ZMod p) (s : List (ZMod p)) : shS a (shS b s) = shS (b + a) s := by
  simp [shS, Function.comp_def, add_assoc]

/-- Shifting by `0` does nothing. -/
theorem shS_zero (s : List (ZMod p)) : shS 0 s = s := by
  simp [shS]

/-- Shifting a sequence is injective. -/
theorem shS_injective (a : ZMod p) : Function.Injective (shS a) :=
  List.map_injective_iff.2 (add_left_injective a)

/-- The cone `x * t`: `x` is put in front of the sequences of `t`. -/
noncomputable def cone (x : ZMod p) : SChain p →ₗ[ZMod p] SChain p :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (x :: ·)

/-- The boundary of a sequence, the alternating sum of the sequences obtained by removing
one element, written with the cone formula. -/
noncomputable def bdS : List (ZMod p) → SChain p
  | [] => 0
  | [_] => 0
  | [x, y] => Finsupp.single [y] 1 - Finsupp.single [x] 1
  | x :: y :: z :: s => Finsupp.single (y :: z :: s) 1 - cone x (bdS (y :: z :: s))

/-- The boundary of chains on sequences, extended linearly. -/
noncomputable def bdSL : SChain p →ₗ[ZMod p] SChain p :=
  Finsupp.linearCombination (ZMod p) bdS

/-- The sum of the coefficients of the sequences of length `1`. -/
noncomputable def eps : SChain p →ₗ[ZMod p] ZMod p :=
  Finsupp.linearCombination (ZMod p) fun s => if s.length = 1 then 1 else 0

/-! ## Elementary computations -/

/-- The cone of a single sequence. -/
theorem cone_single (x : ZMod p) (s : List (ZMod p)) (c : ZMod p) :
    cone x (Finsupp.single s c) = Finsupp.single (x :: s) c := by
  simp [cone, Finsupp.mapDomain_single]

/-- The boundary of a single sequence. -/
theorem bdSL_single (s : List (ZMod p)) (c : ZMod p) :
    bdSL (Finsupp.single s c) = c • bdS s := by
  simp [bdSL, Finsupp.linearCombination_single]

/-- The action on a single sequence. -/
theorem actG_single (a : ZMod p) (s : List (ZMod p)) (c : ZMod p) :
    actG shS a (Finsupp.single s c) = Finsupp.single (shS a s) c := by
  simp [actG, Finsupp.mapDomain_single]

/-- `eps` on a single sequence. -/
theorem eps_single (s : List (ZMod p)) (c : ZMod p) :
    eps (Finsupp.single s c) = if s.length = 1 then c else 0 := by
  simp [eps, Finsupp.linearCombination_single]

/-- The coefficient of the action: `(a • t)(s) = t(s - a)`. -/
theorem actG_apply (a : ZMod p) (t : SChain p) (s : List (ZMod p)) :
    actG shS a t s = t (shS (-a) s) := by
  have hs : s = shS a (shS (-a) s) := by simp [shS_shS, shS_zero]
  conv_lhs => rw [hs]
  rw [actG, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply (shS_injective a)]

/-- The cone formula on sequences, in dimension at least `1`. -/
theorem bdS_cons_cons (x y : ZMod p) (r : List (ZMod p)) (hr : r ≠ []) :
    bdS (x :: y :: r) = Finsupp.single (y :: r) 1 - cone x (bdS (y :: r)) := by
  obtain ⟨z, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  rw [bdS]

/-- A sequence in the support of `mapDomain f t` is the image of a sequence of the support
of `t`. -/
theorem mem_support_mapDomain {f : List (ZMod p) → List (ZMod p)} {t : SChain p}
    {s : List (ZMod p)} (hs : s ∈ (Finsupp.mapDomain f t).support) :
    ∃ u ∈ t.support, f u = s := by
  classical
  simpa using Finsupp.mapDomain_support hs

/-- The cone of a chain has no empty sequence. -/
theorem cone_apply_nil (x : ZMod p) (u : SChain p) : cone x u [] = 0 := by
  rw [cone, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

/-- The boundary of a sequence has no empty sequence. -/
theorem bdS_apply_nil : ∀ s : List (ZMod p), bdS s [] = 0
  | [] => rfl
  | [_] => rfl
  | [x, y] => by simp [bdS]
  | x :: y :: z :: s => by simp [bdS, cone_apply_nil]

/-- The sequences of the boundary of a sequence are one shorter. -/
theorem bdS_support : ∀ (s : List (ZMod p)), ∀ u ∈ (bdS s).support, u.length + 1 = s.length
  | [] => by simp [bdS]
  | [_] => by simp [bdS]
  | [x, y] => by
    classical
    intro u hu
    rcases Finset.mem_union.1 (Finsupp.support_sub hu) with h | h <;>
      · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h
        split_ifs at h with h'
        · subst h'; rfl
        · exact absurd rfl h
  | x :: y :: z :: s => by
    classical
    intro u hu
    rw [bdS] at hu
    rcases Finset.mem_union.1 (Finsupp.support_sub hu) with h | h
    · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h
      split_ifs at h with h'
      · subst h'; rfl
      · exact absurd rfl h
    · rw [cone, Finsupp.lmapDomain_apply] at h
      obtain ⟨v, hv, rfl⟩ := mem_support_mapDomain h
      have := bdS_support (y :: z :: s) v hv
      simp only [List.length_cons] at this ⊢
      omega

/-- `eps` of a cone is the coefficient of the empty sequence. -/
theorem eps_cone (x : ZMod p) (u : SChain p) : eps (cone x u) = u [] := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single s c => simp [cone_single, eps_single, Finsupp.single_apply]

/-- `eps` kills the boundary of a sequence. -/
theorem eps_bdS : ∀ s : List (ZMod p), eps (bdS s) = 0
  | [] => by simp [bdS]
  | [_] => by simp [bdS]
  | [x, y] => by simp [bdS, eps_single]
  | x :: y :: z :: s => by simp [bdS, eps_single, eps_cone, bdS_apply_nil]

/-- The cone formula on a single sequence of length at least `2`. -/
theorem bdS_cone_single (x : ZMod p) (s : List (ZMod p)) (hs : 2 ≤ s.length) :
    bdS (x :: s) = Finsupp.single s 1 - cone x (bdS s) := by
  match s, hs with
  | y :: z :: r, _ => rw [bdS]

/-- The cone formula `∂ (x * t) = t - x * ∂ t`, in dimension at least `1`. -/
theorem bdSL_cone (x : ZMod p) (t : SChain p) (ht : ∀ s ∈ t.support, 2 ≤ s.length) :
    bdSL (cone x t) = t - cone x (bdSL t) := by
  calc bdSL (cone x t)
      = t.sum fun s c => Finsupp.single s c - cone x (bdSL (Finsupp.single s c)) := by
        conv_lhs => rw [← Finsupp.sum_single t]
        simp only [map_finsuppSum]
        refine Finsupp.sum_congr fun s hs => ?_
        rw [cone_single, bdSL_single, bdSL_single, bdS_cone_single x s (ht s hs), map_smul,
          smul_sub, Finsupp.smul_single_one]
    _ = t - cone x (bdSL t) := by
        rw [Finsupp.sum_sub, Finsupp.sum_single]
        congr 1
        conv_rhs => rw [← Finsupp.sum_single t]
        simp only [map_finsuppSum]

/-- The cone formula `∂ (x * t) = t - ε(t) (x)`, in dimension `0`. -/
theorem bdSL_cone_zero (x : ZMod p) (t : SChain p) (ht : ∀ s ∈ t.support, s.length = 1) :
    bdSL (cone x t) = t - eps t • Finsupp.single [x] 1 := by
  have he : eps t • Finsupp.single [x] (1 : ZMod p) = t.sum fun _ c => Finsupp.single [x] c := by
    have hs : ∀ c : ZMod p, Finsupp.single [x] c = Finsupp.singleAddHom [x] c := fun _ => rfl
    rw [Finsupp.smul_single_one, eps, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
    simp only [hs]
    rw [← map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    simp [ht s hs]
  rw [he]
  calc bdSL (cone x t)
      = t.sum fun s c => Finsupp.single s c - Finsupp.single [x] c := by
        conv_lhs => rw [← Finsupp.sum_single t]
        simp only [map_finsuppSum]
        refine Finsupp.sum_congr fun s hs => ?_
        match s, ht s hs with
        | [y], _ =>
          rw [cone_single, bdSL_single]
          simp [bdS, smul_sub]
    _ = _ := by rw [Finsupp.sum_sub, Finsupp.sum_single]

theorem cone_act (a x : ZMod p) (t : SChain p) :
    actG shS a (cone x t) = cone (x + a) (actG shS a t) := by
  rw [actG, cone, cone, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  rfl

/-- The action commutes with the boundary of a sequence. -/
theorem bdS_shS (a : ZMod p) : ∀ s : List (ZMod p), bdS (shS a s) = actG shS a (bdS s)
  | [] => by simp [shS, bdS]
  | [_] => by simp [shS, bdS]
  | [x, y] => by simp [shS, bdS, actG_single]
  | x :: y :: z :: s => by
    have ih := bdS_shS a (y :: z :: s)
    have e1 : shS a (y :: z :: s) = (y + a) :: shS a (z :: s) := rfl
    have e : shS a (x :: y :: z :: s) = (x + a) :: (y + a) :: shS a (z :: s) := rfl
    rw [e, bdS_cons_cons _ _ _ (by simp [shS]), ← e1, ih, bdS, map_sub, actG_single,
      cone_act]

theorem bdSL_act (a : ZMod p) (t : SChain p) :
    bdSL (actG shS a t) = actG shS a (bdSL t) := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single s c => rw [actG_single, bdSL_single, bdSL_single, map_smul, bdS_shS]

/-- `ε(∂ t) = 0`. -/
theorem eps_bdSL (t : SChain p) : eps (bdSL t) = 0 := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single s c => simp [bdSL_single, eps_bdS]

theorem eps_act (a : ZMod p) (t : SChain p) : eps (actG shS a t) = eps t := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single s c => simp [actG_single, eps_single, shS]

theorem mem_support_bdSL {t : SChain p} {s : List (ZMod p)} (hs : s ∈ (bdSL t).support) :
    s ≠ [] := by
  have h0 : ∀ t : SChain p, bdSL t [] = 0 := by
    intro t
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single s c => simp [bdSL_single, bdS_apply_nil]
  rintro rfl
  exact (Finsupp.mem_support_iff.1 hs) (h0 t)

/-- The boundary of the boundary of a sequence is `0`. -/
theorem bdSL_bdS : ∀ s : List (ZMod p), bdSL (bdS s) = 0
  | [] => by simp [bdS]
  | [_] => by simp [bdS]
  | [x, y] => by simp [bdS, bdSL_single]
  | x :: y :: z :: [] => by
    rw [bdS, map_sub, bdSL_single, one_smul,
      bdSL_cone_zero _ _ (fun u hu => by have := bdS_support _ u hu; simp at this ⊢; omega),
      eps_bdS, zero_smul, sub_zero, sub_self]
  | x :: y :: z :: w :: s => by
    rw [bdS, map_sub, bdSL_single, one_smul,
      bdSL_cone _ _ (fun u hu => by have := bdS_support _ u hu; simp at this ⊢; omega),
      bdSL_bdS (y :: z :: w :: s), map_zero, sub_zero, sub_self]

/-- `∂ ∂ = 0` on sequences. -/
theorem bdSL_bdSL (x : SChain p) : bdSL (bdSL x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single s c => simp [bdSL_single, bdSL_bdS]

/-! ## Degenerate chains -/

/-- A sequence is degenerate if two consecutive elements are equal. -/
def Degen (s : List (ZMod p)) : Prop := ¬ s.IsChain (· ≠ ·)

/-- A chain is degenerate if all its sequences are degenerate. -/
def DegC (t : SChain p) : Prop := ∀ s ∈ t.support, Degen s

/-- A chain is degenerate iff its coefficients at the nondegenerate sequences vanish. -/
theorem degC_iff {t : SChain p} : DegC t ↔ ∀ s, ¬ Degen s → t s = 0 := by
  constructor
  · intro h s hs
    by_contra h'
    exact hs (h s (Finsupp.mem_support_iff.2 h'))
  · intro h s hs
    by_contra h'
    exact (Finsupp.mem_support_iff.1 hs) (h s h')

/-- Degeneracy of a sequence with two first elements. -/
theorem degen_cons_cons (x y : ZMod p) (r : List (ZMod p)) :
    Degen (x :: y :: r) ↔ x = y ∨ Degen (y :: r) := by
  simp only [Degen, List.isChain_cons_cons]
  tauto

/-- A degenerate sequence has length at least `2`. -/
theorem Degen.two_le {s : List (ZMod p)} (h : Degen s) : 2 ≤ s.length := by
  match s, h with
  | [], h => exact absurd List.isChain_nil h
  | [_], h => exact absurd (List.isChain_singleton _) h
  | _ :: _ :: _, _ => simp

/-- Degeneracy is invariant under the action. -/
theorem degen_shS (a : ZMod p) (s : List (ZMod p)) : Degen (shS a s) ↔ Degen s := by
  simp [Degen, shS, List.isChain_map]

/-- Prefixing keeps degeneracy. -/
theorem Degen.cons {s : List (ZMod p)} (x : ZMod p) (h : Degen s) : Degen (x :: s) :=
  fun h' => h (by simpa using h'.tail)

theorem degC_zero : DegC (0 : SChain p) := by
  simp [DegC]

theorem DegC.add {t t' : SChain p} (h : DegC t) (h' : DegC t') : DegC (t + t') := by
  rw [degC_iff] at *
  intro s hs
  simp [h s hs, h' s hs]

theorem DegC.sub {t t' : SChain p} (h : DegC t) (h' : DegC t') : DegC (t - t') := by
  rw [degC_iff] at *
  intro s hs
  simp [h s hs, h' s hs]

theorem DegC.smul {t : SChain p} (a : ZMod p) (h : DegC t) : DegC (a • t) := by
  rw [degC_iff] at *
  intro s hs
  simp [h s hs]

/-- A single degenerate sequence is a degenerate chain. -/
theorem degC_single {s : List (ZMod p)} (c : ZMod p) (h : Degen s) :
    DegC (Finsupp.single s c) := by
  classical
  intro u hu
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hu
  split_ifs at hu with h'
  · exact h' ▸ h
  · exact absurd rfl hu

/-- A finite sum of degenerate chains is degenerate. -/
theorem degC_finsetSum {ι : Type*} (S : Finset ι) (f : ι → SChain p)
    (h : ∀ i ∈ S, DegC (f i)) : DegC (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using degC_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- Lemma "Degenerate chains", for the cones. -/
theorem DegC.cone {t : SChain p} (x : ZMod p) (h : DegC t) : DegC (cone x t) := by
  intro s hs
  rw [SeqChains.cone, Finsupp.lmapDomain_apply] at hs
  obtain ⟨u, hu, rfl⟩ := mem_support_mapDomain hs
  exact (h u hu).cons x

/-- The double cone `x * (x * u)` is degenerate. -/
theorem degC_cone_cone (x : ZMod p) (u : SChain p) : DegC (cone x (cone x u)) := by
  intro s hs
  rw [cone, Finsupp.lmapDomain_apply] at hs
  obtain ⟨v, hv, rfl⟩ := mem_support_mapDomain hs
  rw [Finsupp.lmapDomain_apply] at hv
  obtain ⟨w, -, rfl⟩ := mem_support_mapDomain hv
  simp [Degen]

/-- The boundary of a degenerate sequence is degenerate. -/
theorem degC_bdS : ∀ s : List (ZMod p), Degen s → DegC (bdS s)
  | [] => fun _ => by simpa [bdS] using degC_zero
  | [_] => fun _ => by simpa [bdS] using degC_zero
  | [x, y] => fun h => by
    have hxy : x = y := by simpa [Degen] using h
    subst hxy
    simpa [bdS] using degC_zero
  | x :: y :: z :: r => fun h => by
    rcases (degen_cons_cons x y _).1 h with hxy | h'
    · subst hxy
      cases r with
      | nil =>
        have e : bdS [x, x, z] = Finsupp.single [x, x] (1 : ZMod p) := by
          rw [bdS, bdS, map_sub, cone_single, cone_single, sub_sub_cancel]
        rw [e]
        exact degC_single _ (by simp [Degen])
      | cons w r =>
        rw [bdS, bdS, map_sub, cone_single, sub_sub_cancel]
        exact degC_cone_cone x _
    · rw [bdS]
      exact (degC_single _ h').sub ((degC_bdS _ h').cone x)

/-- Lemma "Degenerate chains", for the boundary. -/
theorem DegC.bdSL {t : SChain p} (h : DegC t) : DegC (bdSL t) := by
  rw [SeqChains.bdSL, Finsupp.linearCombination_apply]
  exact degC_finsetSum _ _ fun s hs => (degC_bdS s (h s hs)).smul _

/-- A degenerate chain has no sequence of length `1`. -/
theorem DegC.eps {t : SChain p} (h : DegC t) : eps t = 0 := by
  rw [SeqChains.eps, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  have := (h s hs).two_le
  simp [show s.length ≠ 1 by omega]

variable [NeZero p]

/-- `σ_d` for `d` even. -/
theorem sigma_even {d : ℕ} (hd : d % 2 = 0) (t : SChain p) :
    sigma shS d t = ∑ a : ZMod p, actG shS a t := by
  simp [Chains.sigma, hd]

/-- `σ_d` for `d` odd. -/
theorem sigma_odd {d : ℕ} (hd : d % 2 ≠ 0) (t : SChain p) :
    sigma shS d t = actG shS 1 t - t := by
  simp [Chains.sigma, hd]

/-- The coefficient of the sum over the orbit. -/
theorem orbitSum_apply (t : SChain p) (u : List (ZMod p)) :
    (∑ a : ZMod p, actG shS a t) u = ∑ a : ZMod p, t (shS a u) := by
  rw [Finsupp.finsetSum_apply]
  simp only [actG_apply]
  exact Equiv.sum_comp (Equiv.neg (ZMod p)) (fun a => t (shS a u))

/-- Every element of `ZMod p` is the opposite of a natural number. -/
theorem exists_neg_natCast (a : ZMod p) : ∃ n : ℕ, a = -(n : ZMod p) :=
  ⟨(-a).val, by simp⟩

/-- Lemma "Exactness": if `σ_d t` is degenerate, then `t - σ_{d+1} t'` is degenerate for
some `t'`. -/
theorem exactness (d : ℕ) (t : SChain p) (ht : ∀ s ∈ t.support, s ≠ [])
    (h : DegC (sigma shS d t)) : ∃ t', DegC (t - sigma shS (d + 1) t') := by
  classical
  have ht0 : t [] = 0 := by
    by_contra h0
    exact ht [] (Finsupp.mem_support_iff.2 h0) rfl
  rw [degC_iff] at h
  by_cases hd : d % 2 = 0
  · -- `σ_d` is the sum over the orbit, `σ_{d+1} = ν - id`.
    have hd1 : (d + 1) % 2 ≠ 0 := by omega
    let f : List (ZMod p) → List (ZMod p) := fun s => shS (-(s.headD 0)) s
    let G : List (ZMod p) → SChain p := fun s =>
      ∑ j ∈ range (s.headD 0).val, Finsupp.single (shS (j : ZMod p) (f s)) 1
    have hG : ∀ s, sigma shS (d + 1) (G s) = Finsupp.single s 1 - Finsupp.single (f s) 1 := by
      intro s
      rw [sigma_odd hd1]
      simp only [G, map_sum, actG_single, shS_shS, ← Finset.sum_sub_distrib]
      have := Finset.sum_range_sub
        (fun j : ℕ => Finsupp.single (shS (j : ZMod p) (f s)) (1 : ZMod p)) (s.headD 0).val
      simp only [Nat.cast_succ, ZMod.natCast_zmod_val, Nat.cast_zero, shS_zero] at this
      rw [this]
      simp [f, shS_shS, shS_zero]
    refine ⟨Finsupp.linearCombination (ZMod p) G t, ?_⟩
    have e : t - sigma shS (d + 1) (Finsupp.linearCombination (ZMod p) G t) =
        t.sum fun s c => Finsupp.single (f s) c := by
      rw [Finsupp.linearCombination_apply, map_finsuppSum]
      nth_rewrite 1 [← Finsupp.sum_single t]
      rw [← Finsupp.sum_sub]
      refine Finsupp.sum_congr fun s _ => ?_
      rw [map_smul, hG, smul_sub, Finsupp.smul_single_one, Finsupp.smul_single_one,
        sub_sub_cancel]
    rw [e, degC_iff]
    intro u hu
    rw [Finsupp.sum_apply]
    simp only [Finsupp.single_apply]
    by_cases hu0 : ∃ u', u = 0 :: u'
    · -- `u` has head `0`: the coefficient is the sum of `t` over the orbit of `u`.
      obtain ⟨u', rfl⟩ := hu0
      have horb := h _ hu
      rw [sigma_even hd, orbitSum_apply] at horb
      have key : ∀ s a, (s = shS a (0 :: u')) ↔ (a = s.headD 0 ∧ f s = 0 :: u') := by
        intro s a
        constructor
        · rintro rfl
          have hh : (shS a (0 :: u')).headD 0 = a := by simp [shS]
          refine ⟨hh.symm, ?_⟩
          show shS (-(shS a (0 :: u')).headD 0) (shS a (0 :: u')) = _
          rw [hh, shS_shS, add_neg_cancel, shS_zero]
        · rintro ⟨rfl, hf⟩
          rw [← hf]
          simp [f, shS_shS, shS_zero]
      calc (t.sum fun s c => if f s = 0 :: u' then c else 0)
          = t.sum fun s c => ∑ a : ZMod p, if s = shS a (0 :: u') then c else 0 := by
            refine Finsupp.sum_congr fun s _ => ?_
            simp only [key, ite_and]
            rw [Finset.sum_ite_eq']
            simp
        _ = ∑ a : ZMod p, t (shS a (0 :: u')) := by
            simp only [Finsupp.sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_ite_eq']
            by_cases h0 : t (shS a (0 :: u')) = 0 <;> simp [h0]
        _ = 0 := horb
    · refine Finset.sum_eq_zero fun s hs => ?_
      dsimp only
      rw [if_neg]
      rintro hfs
      obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil (ht s hs)
      exact hu0 ⟨List.map (· + -x) r, by rw [← hfs]; simp [f, shS]⟩
  · -- `σ_d = ν - id`, `σ_{d+1}` is the sum over the orbit.
    have hd1 : (d + 1) % 2 = 0 := by omega
    have h1 : ∀ u, ¬ Degen u → t (shS (-1) u) = t u := by
      intro u hu
      have := h u hu
      rw [sigma_odd hd, Finsupp.sub_apply, actG_apply] at this
      exact sub_eq_zero.1 this
    have hn : ∀ n : ℕ, ∀ u, ¬ Degen u → t (shS (-(n : ZMod p)) u) = t u := by
      intro n
      induction n with
      | zero => intro u _; simp [shS_zero]
      | succ n ih =>
        intro u hu
        have e : shS (-((n + 1 : ℕ) : ZMod p)) u = shS (-1) (shS (-(n : ZMod p)) u) := by
          rw [shS_shS]; push_cast; ring_nf
        rw [e, h1 _ (by rwa [degen_shS]), ih u hu]
    have hinv : ∀ a u, ¬ Degen u → t (shS a u) = t u := by
      intro a u hu
      obtain ⟨n, rfl⟩ := exists_neg_natCast a
      exact hn n u hu
    refine ⟨t.filter fun s => s.headD 0 = 0, ?_⟩
    rw [degC_iff]
    intro u hu
    rw [sigma_even hd1, Finsupp.sub_apply, orbitSum_apply]
    simp only [Finsupp.filter_apply]
    cases u with
    | nil => simp [shS, ht0]
    | cons x r =>
      have e : ∀ a : ZMod p, ((shS a (x :: r)).headD 0 = 0) ↔ a = -x := by
        intro a
        simp [shS, eq_neg_iff_add_eq_zero, add_comm]
      simp only [e]
      rw [Finset.sum_ite_eq']
      simp [hinv (-x) _ hu]

end Lax131068Proofs.SeqChains

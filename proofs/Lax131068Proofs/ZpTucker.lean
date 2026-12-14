import Lax131068.ZpTucker
import Lax131068Proofs.CellChains
import Lax131068Proofs.SeqChains

/-!
# A Tucker lemma for `ZMod p`

Paragraphs "From cells to sequences of labels" and "Conclusion" of the proof of the Tucker
lemma in the paper.
-/

namespace Lax131068Proofs.ZpTucker

open Finset Lax131068.StarComplex Lax131068Proofs.Chains Lax131068Proofs.CellChains
  Lax131068Proofs.SeqChains

variable {p : ℕ}

/-! ## Supports of chains on sequences -/

/-- The sequences of a linear combination are sequences of the combined chains. -/
theorem mem_support_lc {α : Type*} (v : α → SChain p) (x : α →₀ ZMod p)
    {s : List (ZMod p)} (hs : s ∈ (Finsupp.linearCombination (ZMod p) v x).support) :
    ∃ c ∈ x.support, s ∈ (v c).support := by
  classical
  rw [Finsupp.linearCombination_apply] at hs
  obtain ⟨c, hc, hs'⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hs)
  exact ⟨c, hc, Finsupp.support_smul hs'⟩

/-- The sequences of a cone `x * t` are the sequences of `t` preceded by `x`. -/
theorem mem_support_cone {x : ZMod p} {t : SChain p} {s : List (ZMod p)}
    (hs : s ∈ (cone x t).support) : ∃ s' ∈ t.support, s = x :: s' := by
  classical
  simp only [cone, Finsupp.lmapDomain_apply] at hs
  obtain ⟨s', h, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
  exact ⟨s', h, rfl⟩

/-- A linear combination of degenerate chains is degenerate. -/
theorem degC_lc {α : Type*} (v : α → SChain p) (x : α →₀ ZMod p)
    (h : ∀ c ∈ x.support, DegC (v c)) : DegC (Finsupp.linearCombination (ZMod p) v x) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_induction _ DegC (fun _ _ => DegC.add) degC_zero
    (fun c hc => (h c hc).smul _)

/-! ## From cells to sequences of labels -/

section Lam

variable (m : Cell p → ZMod p)

/-- The map `Λ` of the paper, in dimension `d`: `Λ(c) = (m(c))` in dimension `0`, and
`Λ(c) = m(c) * Λ(∂ c)` otherwise. -/
noncomputable def lam : ℕ → Cell p → SChain p
  | 0, c => Finsupp.single [m c] 1
  | d + 1, c => cone (m c) (Finsupp.linearCombination (ZMod p) (lam d) (bd c))

/-- `Λ` extended linearly to the chains on cells. -/
noncomputable def lamL (d : ℕ) : CChain p →ₗ[ZMod p] SChain p :=
  Finsupp.linearCombination (ZMod p) (lam m d)

theorem lam_succ (d : ℕ) (c : Cell p) : lam m (d + 1) c = cone (m c) (lamL m d (bd c)) := by
  rw [lam]; rfl

theorem mem_support_lam (d : ℕ) (c : Cell p) {s : List (ZMod p)}
    (hs : s ∈ (lam m d c).support) : s.length = d + 1 := by
  induction d generalizing c s with
  | zero =>
    rw [lam] at hs
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]
    rfl
  | succ d ih =>
    rw [lam] at hs
    obtain ⟨s', hs', rfl⟩ := mem_support_cone hs
    obtain ⟨f, -, hf⟩ := mem_support_lc _ _ hs'
    simp [ih f hf]

/-- The sequences of `Λ(c)` start with `m(c)`. -/
theorem lam_head (d : ℕ) (c : Cell p) {s : List (ZMod p)} (hs : s ∈ (lam m d c).support) :
    ∃ s', s = m c :: s' := by
  cases d with
  | zero =>
    rw [lam] at hs
    exact ⟨[], Finset.mem_singleton.mp (Finsupp.support_single_subset hs)⟩
  | succ d =>
    rw [lam] at hs
    obtain ⟨s', -, rfl⟩ := mem_support_cone hs
    exact ⟨s', rfl⟩

/-- The sequences of `Λ(x)` have length `d + 1`. -/
theorem mem_support_lamL (d : ℕ) (x : CChain p) {s : List (ZMod p)}
    (hs : s ∈ (lamL m d x).support) : s.length = d + 1 := by
  obtain ⟨f, -, hf⟩ := mem_support_lc _ _ hs
  exact mem_support_lam m d f hf

theorem eps_lamL (x : CChain p) : eps (lamL m 0 x) = x.sum fun _ a => a := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.sum_add_index'] <;> simp
  | single c a => simp [lamL, lam, eps]

/-- The identity `∂ Λ = Λ ∂` on the cells extends linearly to the chains. -/
theorem bdSL_lamL_of {d : ℕ} (h : ∀ c, bdSL (lam m (d + 1) c) = lamL m d (bd c))
    (x : CChain p) : bdSL (lamL m (d + 1) x) = lamL m d (bdL x) := by
  have : bdSL ∘ₗ lamL m (d + 1) = lamL m d ∘ₗ bdL := by
    apply Finsupp.lhom_ext
    intro c a
    simp only [LinearMap.comp_apply, lamL, bdL, Finsupp.linearCombination_single, map_smul]
    rw [h]
    rfl
  exact LinearMap.congr_fun this x

/-- `∂ Λ(c) = Λ(∂ c)` for every cell `c` (Lemma "Sequences of labels" (a)). -/
theorem bd_lam : ∀ (d : ℕ) (c : Cell p), bdSL (lam m (d + 1) c) = lamL m d (bd c)
  | 0, c => by
    have ht : ∀ s ∈ (lamL m 0 (bd c)).support, s.length = 1 := fun s hs =>
      mem_support_lamL m 0 _ hs
    rw [lam_succ, bdSL_cone_zero _ _ ht, eps_lamL, sum_bd, zero_smul, sub_zero]
  | d + 1, c => by
    have ht : ∀ s ∈ (lamL m (d + 1) (bd c)).support, 2 ≤ s.length := fun s hs => by
      rw [mem_support_lamL m (d + 1) _ hs]; omega
    rw [lam_succ, bdSL_cone _ _ ht, bdSL_lamL_of m (bd_lam d), bdL_bd, map_zero, map_zero,
      sub_zero]

variable {n M : ℕ}

/-- If `Λ` commutes with the action on the cells of `y`, then on `y`. -/
theorem lamL_act_of (d : ℕ) (a : ZMod p) (y : CChain p)
    (h : ∀ c ∈ y.support, lam m d (shift a c) = actG shS a (lam m d c)) :
    lamL m d (act a y) = actG shS a (lamL m d y) := by
  show Finsupp.linearCombination (ZMod p) (lam m d) (Finsupp.mapDomain (shift a) y) =
    actG shS a (Finsupp.linearCombination (ZMod p) (lam m d) y)
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, map_finsuppSum]
  apply Finsupp.sum_congr
  intro c hc
  rw [Function.comp_apply, h c hc, map_smul]

/-- `Λ(ν c) = ν Λ(c)` (Lemma "Sequences of labels" (b)). -/
theorem lam_shift (hm : ∀ c, InK n (M + 1) c → ∀ a, m (shift a c) = m c + a) (d : ℕ)
    {c : Cell p} (hc : InK n (M + 1) c) (a : ZMod p) :
    lam m d (shift a c) = actG shS a (lam m d c) := by
  induction d generalizing c with
  | zero =>
    simp [lam, actG, hm c hc a, shS]
  | succ d ih =>
    rw [lam_succ, lam_succ, hm c hc a, bd_shift,
      lamL_act_of m d a (bd c) (fun c' hc' => ih (inK_facet hc (mem_support_bd hc').1)),
      cone_act]

/-- If `ρ(c) < dim c`, then `Λ(c)` is degenerate (Lemma "Sequences of labels" (c)). -/
theorem degC_lam {ρ : Cell p → ℕ}
    (hfac : ∀ c f, InK n (M + 1) c → IsFacet f c → m f = m c ∨ ρ f < ρ c) (d : ℕ)
    {c : Cell p} (hc : InK n (M + 1) c) (hd : dim c = d) (hρ : ρ c < d) :
    DegC (lam m d c) := by
  induction d generalizing c with
  | zero => omega
  | succ d ih =>
    intro s hs
    rw [lam_succ] at hs
    obtain ⟨s', hs', rfl⟩ := mem_support_cone hs
    obtain ⟨f, hf, hsf⟩ := mem_support_lc _ _ hs'
    obtain ⟨hfc, hdf⟩ := mem_support_bd hf
    rcases hfac c f hc hfc with h | h
    · obtain ⟨s'', rfl⟩ := lam_head m d f hsf
      rw [h]
      intro hch
      exact (List.isChain_cons_cons.mp hch).1 rfl
    · have := ih (inK_facet hc hfc) (by omega) (by omega) s' hsf
      exact fun hch => this hch.tail

/-- `Λ` commutes with `σ_e` on the chains supported by cells of K. -/
theorem lamL_sig [NeZero p] (hm : ∀ c, InK n (M + 1) c → ∀ a, m (shift a c) = m c + a)
    (d e : ℕ) (y : CChain p) (hy : ∀ c ∈ y.support, InK n (M + 1) c) :
    lamL m d (sig e y) = sigma shS e (lamL m d y) := by
  have hact : ∀ a, lamL m d (act a y) = actG shS a (lamL m d y) := fun a =>
    lamL_act_of m d a y (fun c hc => lam_shift m hm d (hy c hc) a)
  simp only [sig, sigma]
  split_ifs
  · simp only [LinearMap.sum_apply, map_sum, hact]
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hact]

end Lam

/-! ## Conclusion -/

/--
---
conclusion: Lax131068.ZpTucker.zp_tucker
---
If no facet changes the first component of the label without decreasing the second one,
the chains `g_d = Λ(h_d)` satisfy `ε(g_0) = 1`, `∂ g_{d+1} = σ_d g_d` and `g_M ≡ 0`, and an
induction from dimension `M` down to dimension `0` gives `ε(g_0) = 0`.
-/
theorem zp_tucker (p n M : ℕ) (hp : 2 ≤ p) (hn : 0 < n)
    (m : Cell p → ZMod p) (ρ : Cell p → ℕ)
    (hm : ∀ c, InK n (M + 1) c → ∀ a, m (shift a c) = m c + a)
    (hρ : ∀ c, InK n (M + 1) c → ρ c < M) :
    ∃ c f, InK n (M + 1) c ∧ IsFacet f c ∧ m f ≠ m c ∧ ρ c ≤ ρ f := by
  classical
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  by_contra hcon
  have hfac : ∀ c f, InK n (M + 1) c → IsFacet f c → m f = m c ∨ ρ f < ρ c := by
    intro c f hc hf
    by_cases h : m f = m c
    · exact Or.inl h
    · right
      by_contra h'
      exact hcon ⟨c, f, hc, hf, h, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → SChain p, ∀ d, g d = lamL m d (hemi n d) := ⟨_, fun _ => rfl⟩
  have hlab : ∀ d ≤ M, ∀ c ∈ (hemi (p := p) n d).support, InK n (M + 1) c ∧ dim c = d :=
    fun d hd c hc =>
      ⟨inK_mono (mem_support_hemi n hn d hc).1 (by omega), (mem_support_hemi n hn d hc).2⟩
  -- `ε(g_0) = 1`
  have h0 : eps (g 0) = 1 := by
    rw [hg, eps_lamL, hemi_zero n hn, Finsupp.sum_single_index rfl]
  -- `∂ g_{d+1} = σ_d g_d`
  have hbd : ∀ d < M, bdSL (g (d + 1)) = sigma shS d (g d) := by
    intro d hd
    rw [hg, hg, bdSL_lamL_of m (bd_lam m d), bd_hemi,
      lamL_sig m hm d d _ (fun c hc => (hlab d hd.le c hc).1)]
  -- `g_M` is degenerate
  have hM : DegC (g M) := by
    rw [hg]
    exact degC_lc _ _ (fun c hc => degC_lam m hfac M (hlab M le_rfl c hc).1
      (hlab M le_rfl c hc).2 (hρ c (hlab M le_rfl c hc).1))
  -- descending induction
  have key : ∀ j ≤ M, ∃ y z : SChain p,
      DegC (g (M - j) - sigma shS (M - j + 1) y - bdSL z) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨0, 0, by simpa using hM⟩
    | succ j ih =>
      intro hj
      obtain ⟨y, z, h⟩ := ih (by omega)
      obtain ⟨d, hd⟩ : ∃ d, d = M - (j + 1) := ⟨_, rfl⟩
      rw [← hd]
      rw [show M - j = d + 1 by omega] at h
      have hdM : d < M := by omega
      have h1 := h.bdSL
      rw [map_sub, map_sub, bdSL_bdSL, sub_zero, hbd d hdM,
        sigma_comm bdSL (fun a x => bdSL_act a x), show d + 1 + 1 = d + 2 from rfl,
        sigma_add_two, ← map_sub] at h1
      have hne : ∀ s ∈ (g d - bdSL y).support, s ≠ [] := by
        intro s hs hnil
        rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h2 | h2
        · rw [hg] at h2
          have := mem_support_lamL m d _ h2
          subst hnil
          simp at this
        · exact mem_support_bdSL h2 hnil
      obtain ⟨t', ht'⟩ := exactness d (g d - bdSL y) hne h1
      exact ⟨t', y, by rwa [sub_right_comm] at ht'⟩
  obtain ⟨y, z, h⟩ := key M le_rfl
  rw [Nat.sub_self] at h
  have h2 := h.eps
  have hs1 : eps (sigma shS (0 + 1) y) = 0 := by
    simp [sigma, eps_act]
  rw [map_sub, map_sub, eps_bdSL, h0, hs1, sub_zero, sub_zero] at h2
  exact one_ne_zero h2

#print axioms zp_tucker

end Lax131068Proofs.ZpTucker

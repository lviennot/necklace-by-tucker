import Lax131068.StarComplex
import Lax131068Proofs.Chains

/-!
# Chains on cells, and the hemispheres

Paragraphs "Chains on cells" and "Hemispheres" of the proof of the Tucker lemma in the paper.
-/

namespace Lax131068Proofs.CellChains

open Finset Lax131068.StarComplex Lax131068Proofs.Chains

variable {p : ℕ}

/-- The chains on cells. -/
abbrev CChain (p : ℕ) : Type := Cell p →₀ ZMod p

/-- The factor is an edge. -/
def Factor.isEdge : Factor p → Bool
  | .vertex _ _ => false
  | .edge _ _ => true

/-- The dimension of a cell, its number of edges. -/
def dim (c : Cell p) : ℕ := c.countP Factor.isEdge

/-- The product `u c` of the paper, on the left, by a fixed cell `u`. -/
noncomputable def pre (u : Cell p) : CChain p →ₗ[ZMod p] CChain p :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (u ++ ·)

/-- The boundary of a cell: the signed sum of its facets, with the product rule
`∂ (x c) = (∂ x) c + (-1)^(dim x) x (∂ c)` and `∂ [k, r] = (k + 1, r) - (k, r)`. -/
noncomputable def bd : Cell p → CChain p
  | [] => 0
  | .vertex k r :: c => pre [.vertex k r] (bd c)
  | .edge k r :: c =>
    Finsupp.single (point (k + 1) r ++ c) 1 - Finsupp.single (point k r ++ c) 1 -
      pre [.edge k r] (bd c)

/-- The boundary of chains on cells, extended linearly. -/
noncomputable def bdL : CChain p →ₗ[ZMod p] CChain p :=
  Finsupp.linearCombination (ZMod p) bd

/-- The action of `ZMod p` on the chains on cells. -/
noncomputable abbrev act (a : ZMod p) : CChain p →ₗ[ZMod p] CChain p := actG shift a

/-! ## Basic computations -/

theorem point_zero (r : ZMod p) : point 0 r = [] := by simp [point]

theorem point_of_ne {k : ℕ} (hk : k ≠ 0) (r : ZMod p) : point k r = [.vertex k r] := by
  simp [point, hk]

theorem mem_point {x : Factor p} {k : ℕ} {r : ZMod p} :
    x ∈ point k r ↔ k ≠ 0 ∧ x = .vertex k r := by
  unfold point; split_ifs with h <;> simp [h]

theorem shift_append (a : ZMod p) (u v : Cell p) : shift a (u ++ v) = shift a u ++ shift a v :=
  List.map_append

theorem shift_cons (a : ZMod p) (x : Factor p) (c : Cell p) :
    shift a (x :: c) = x.shift a :: shift a c := rfl

theorem shift_point (a : ZMod p) (k : ℕ) (r : ZMod p) :
    shift a (point k r) = point k (r + a) := by
  unfold point; split_ifs <;> rfl

theorem pre_single (u c : Cell p) (b : ZMod p) :
    pre u (Finsupp.single c b) = Finsupp.single (u ++ c) b := by
  simp [pre, Finsupp.mapDomain_single]

theorem pre_nil (x : CChain p) : pre [] x = x := by
  simp only [pre, Finsupp.lmapDomain_apply, List.nil_append]
  exact Finsupp.mapDomain_id

theorem pre_point_zero (r : ZMod p) (x : CChain p) : pre (point 0 r) x = x := by
  rw [point_zero, pre_nil]

theorem act_single (a : ZMod p) (c : Cell p) (b : ZMod p) :
    act a (Finsupp.single c b) = Finsupp.single (shift a c) b := by
  simp [actG, Finsupp.mapDomain_single]

/-- The action on a product. -/
theorem act_pre (a : ZMod p) (u : Cell p) (x : CChain p) :
    act a (pre u x) = pre (shift a u) (act a x) := by
  simp only [actG, pre, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext c
  exact shift_append a u c

theorem bdL_single (c : Cell p) (b : ZMod p) : bdL (Finsupp.single c b) = b • bd c := by
  simp [bdL, Finsupp.linearCombination_single]

theorem bdL_single_one (c : Cell p) : bdL (Finsupp.single c 1) = bd c := by
  rw [bdL_single, one_smul]

/-- Two linear maps on the chains on cells that agree on the cells agree. -/
theorem ext_cells {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    {f g : CChain p →ₗ[ZMod p] M}
    (h : ∀ c, f (Finsupp.single c 1) = g (Finsupp.single c 1)) (x : CChain p) : f x = g x := by
  have : f = g := by
    refine Finsupp.lhom_ext fun c b => ?_
    have e : Finsupp.single c b = b • Finsupp.single c (1 : ZMod p) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]
  rw [this]

/-- The boundary of the product by a vertex. -/
theorem bdL_pre_vertex (k : ℕ) (r : ZMod p) (x : CChain p) :
    bdL (pre [.vertex k r] x) = pre [.vertex k r] (bdL x) := by
  refine ext_cells (f := bdL ∘ₗ pre [.vertex k r]) (g := pre [.vertex k r] ∘ₗ bdL)
    (fun c => ?_) x
  simp only [LinearMap.comp_apply, pre_single, bdL_single_one]
  rfl

theorem bd_point_append (k : ℕ) (r : ZMod p) (c : Cell p) :
    bd (point k r ++ c) = pre (point k r) (bd c) := by
  by_cases hk : k = 0
  · subst hk; simp only [point_zero, List.nil_append, pre_nil]
  · rw [point_of_ne hk]; rfl

/-- The product rule for the product by an edge. -/
theorem bdL_pre_edge (k : ℕ) (r : ZMod p) (x : CChain p) :
    bdL (pre [.edge k r] x) =
      pre (point (k + 1) r) x - pre (point k r) x - pre [.edge k r] (bdL x) := by
  refine ext_cells (f := bdL ∘ₗ pre [.edge k r])
    (g := pre (point (k + 1) r) - pre (point k r) - pre [.edge k r] ∘ₗ bdL) (fun c => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, pre_single, bdL_single_one]
  rfl

theorem isAct_shift : IsAct (shift (p := p)) := by
  constructor
  intro a b c
  simp only [shift, List.map_map]
  congr 1
  funext x
  cases x <;> simp [Factor.shift, add_assoc]

/-! ## Supports and dimensions -/

theorem mem_support_sub {x y : CChain p} {f : Cell p} (h : f ∈ (x - y).support) :
    f ∈ x.support ∨ f ∈ y.support := by
  by_contra hc
  simp only [not_or, Finsupp.mem_support_iff, not_not] at hc
  simp [Finsupp.mem_support_iff, hc.1, hc.2] at h

theorem mem_support_add {x y : CChain p} {f : Cell p} (h : f ∈ (x + y).support) :
    f ∈ x.support ∨ f ∈ y.support := by
  by_contra hc
  simp only [not_or, Finsupp.mem_support_iff, not_not] at hc
  simp [Finsupp.mem_support_iff, hc.1, hc.2] at h

theorem mem_support_single {c f : Cell p} {b : ZMod p} (h : f ∈ (Finsupp.single c b).support) :
    f = c := by
  simpa using Finsupp.support_single_subset h

theorem exists_of_mem_support_mapDomain {g : Cell p → Cell p} {x : CChain p} {f : Cell p}
    (h : f ∈ (Finsupp.mapDomain g x).support) : ∃ c ∈ x.support, f = g c := by
  classical
  have := Finsupp.mapDomain_support h
  simp only [Finset.mem_image] at this
  obtain ⟨c, hc, rfl⟩ := this
  exact ⟨c, hc, rfl⟩

theorem mem_support_pre {u f : Cell p} {x : CChain p} (h : f ∈ (pre u x).support) :
    ∃ c ∈ x.support, f = u ++ c :=
  exists_of_mem_support_mapDomain h

theorem dim_cons_vertex (k : ℕ) (r : ZMod p) (c : Cell p) : dim (.vertex k r :: c) = dim c := by
  simp [dim, Factor.isEdge]

theorem dim_cons_edge (k : ℕ) (r : ZMod p) (c : Cell p) : dim (.edge k r :: c) = dim c + 1 := by
  simp only [dim, List.countP_cons, Factor.isEdge, if_true]

theorem dim_point_append (k : ℕ) (r : ZMod p) (c : Cell p) : dim (point k r ++ c) = dim c := by
  unfold point; split_ifs
  · rfl
  · exact dim_cons_vertex k r c

theorem dim_shift (a : ZMod p) (c : Cell p) : dim (shift a c) = dim c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    cases x with
    | vertex k r => simp only [shift_cons, Factor.shift, dim_cons_vertex]; exact ih
    | edge k r => simp only [shift_cons, Factor.shift, dim_cons_edge]; rw [← ih]

theorem isFacet_cons {f c : Cell p} (x : Factor p) (h : IsFacet f c) :
    IsFacet (x :: f) (x :: c) := by
  obtain ⟨u, v, k, r, rfl, hf⟩ := h
  refine ⟨x :: u, v, k, r, rfl, ?_⟩
  rcases hf with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem isFacet_point (j k : ℕ) (r : ZMod p) (c : Cell p) (hj : j = k ∨ j = k + 1) :
    IsFacet (point j r ++ c) (.edge k r :: c) := by
  refine ⟨[], c, k, r, rfl, ?_⟩
  rcases hj with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-! ## Lemma "Chains on cells" -/

/-- `∂ ∂ = 0` (Lemma "Chains on cells" (a)). -/
theorem bdL_bd (c : Cell p) : bdL (bd c) = 0 := by
  induction c with
  | nil => simp [bd]
  | cons x c ih =>
    cases x with
    | vertex k r => simp only [bd, bdL_pre_vertex, ih, map_zero]
    | edge k r =>
      simp only [bd, map_sub, bdL_single_one, bd_point_append, bdL_pre_edge, ih, map_zero,
        sub_zero, sub_self]

theorem bdL_bdL (x : CChain p) : bdL (bdL x) = 0 := by
  refine ext_cells (f := bdL ∘ₗ bdL) (g := 0) (fun c => ?_) x
  simp [bdL_single_one, bdL_bd]

/-- The sum of the coefficients of a boundary is `0` (Lemma "Chains on cells" (a)). -/
theorem sum_bd (c : Cell p) : (bd c).sum (fun _ a => a) = 0 := by
  have htot : ∀ y : CChain p,
      y.sum (fun _ a => a) = Finsupp.linearCombination (ZMod p) (fun _ => (1 : ZMod p)) y := by
    intro y
    simp [Finsupp.linearCombination_apply]
  have hpre : ∀ (u : Cell p) (y : CChain p),
      Finsupp.linearCombination (ZMod p) (fun _ => (1 : ZMod p)) (pre u y) =
        Finsupp.linearCombination (ZMod p) (fun _ => (1 : ZMod p)) y := by
    intro u y
    refine ext_cells (f := Finsupp.linearCombination (ZMod p) (fun _ => (1 : ZMod p)) ∘ₗ pre u)
      (g := Finsupp.linearCombination (ZMod p) (fun _ => (1 : ZMod p))) (fun c => ?_) y
    simp [pre_single, Finsupp.linearCombination_single]
  rw [htot]
  induction c with
  | nil => simp [bd]
  | cons x c ih =>
    cases x with
    | vertex k r => simp only [bd, hpre, ih]
    | edge k r =>
      simp only [bd, map_sub, hpre, ih, Finsupp.linearCombination_single]
      simp

/-- The cells of `∂ c` are facets of `c`, with one edge less ("Thus `∂ c` is a signed sum
of the facets of `c`" in the paper). -/
theorem mem_support_bd {c f : Cell p} (h : f ∈ (bd c).support) :
    IsFacet f c ∧ dim f + 1 = dim c := by
  induction c generalizing f with
  | nil => simp [bd] at h
  | cons x c ih =>
    cases x with
    | vertex k r =>
      obtain ⟨g, hg, rfl⟩ := mem_support_pre h
      obtain ⟨h1, h2⟩ := ih hg
      exact ⟨isFacet_cons _ h1, by simp only [List.singleton_append, dim_cons_vertex, h2]⟩
    | edge k r =>
      rcases mem_support_sub h with h | h
      · rcases mem_support_sub h with h | h
        · rw [mem_support_single h]
          exact ⟨isFacet_point _ _ _ _ (Or.inr rfl), by rw [dim_point_append, dim_cons_edge]⟩
        · rw [mem_support_single h]
          exact ⟨isFacet_point _ _ _ _ (Or.inl rfl), by rw [dim_point_append, dim_cons_edge]⟩
      · obtain ⟨g, hg, rfl⟩ := mem_support_pre h
        obtain ⟨h1, h2⟩ := ih hg
        exact ⟨isFacet_cons _ h1, by simp only [List.singleton_append, dim_cons_edge, h2]⟩

/-- The boundary commutes with the action (Lemma "Chains on cells" (b)). -/
theorem bd_shift (a : ZMod p) (c : Cell p) : bd (shift a c) = act a (bd c) := by
  induction c with
  | nil => simp [bd, shift]
  | cons x c ih =>
    cases x with
    | vertex k r =>
      rw [shift_cons]
      simp only [Factor.shift, bd, ih, act_pre]
      rfl
    | edge k r =>
      rw [shift_cons]
      simp only [Factor.shift, bd, ih, act_pre, map_sub, act_single, shift_append, shift_point]
      rfl

/-- The boundary commutes with the action, on chains (Lemma "Chains on cells" (b)). -/
theorem bdL_act (a : ZMod p) (x : CChain p) : bdL (act a x) = act a (bdL x) := by
  refine ext_cells (f := bdL ∘ₗ act a) (g := act a ∘ₗ bdL) (fun c => ?_) x
  simp only [LinearMap.comp_apply, act_single, bdL_single_one, bd_shift]

/-! ## The cells of K -/

variable {n : ℕ}

theorem inK_mono {N N' : ℕ} {c : Cell p} (h : InK n N c) (hN : N ≤ N') : InK n N' c :=
  ⟨h.1, h.2.1, h.2.2.trans hN⟩

/-- Replacing an edge of a cell of K by one of its ends gives a cell of K. -/
theorem inK_point {N k j : ℕ} {r : ZMod p} {u v : Cell p} (hj : j ≤ n)
    (h : InK n N (u ++ [.edge k r] ++ v)) : InK n N (u ++ point j r ++ v) := by
  obtain ⟨hin, ⟨r', hr'⟩, hlen⟩ := h
  refine ⟨?_, ⟨r', ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hin x (by simp [hx])
    · obtain ⟨hj0, rfl⟩ := mem_point.mp hx
      exact ⟨Nat.one_le_iff_ne_zero.mpr hj0, hj⟩
    · exact hin x (by simp [hx])
  · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hr' ⊢
    rcases hr' with hr' | hr'
    · exact Or.inl (Or.inl hr')
    · exact Or.inr hr'
  · simp only [List.length_append, List.length_singleton] at hlen ⊢
    have : (point j r).length ≤ 1 := by unfold point; split_ifs <;> simp
    omega

/-- A facet of a cell of K is a cell of K (Lemma "Chains on cells" (d)). -/
theorem inK_facet {N : ℕ} {c f : Cell p} (hc : InK n N c) (hf : IsFacet f c) :
    InK n N f := by
  obtain ⟨u, v, k, r, rfl, hf⟩ := hf
  have hk : k < n := hc.1 (.edge k r) (by simp)
  rcases hf with rfl | rfl
  · exact inK_point hk.le hc
  · exact inK_point hk hc

/-- The product of a cell of K and a cell of the star, with the cell of K on the left, is a
cell of K (Lemma "Chains on cells" (d)). -/
theorem inK_append_left {N N' : ℕ} {u c : Cell p} (hu : InK n N u) (hc : ∀ x ∈ c, x.IsIn n)
    (hlen : c.length ≤ N') : InK n (N + N') (u ++ c) := by
  obtain ⟨h1, ⟨r, hr⟩, h3⟩ := hu
  refine ⟨?_, ⟨r, List.mem_append_left _ hr⟩, by simp only [List.length_append]; omega⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · exact hc x hx

/-- The product of a cell of the star and a cell of K, with the cell of K on the right, is a
cell of K (Lemma "Chains on cells" (d)). -/
theorem inK_append_right {N N' : ℕ} {c u : Cell p} (hc : ∀ x ∈ c, x.IsIn n)
    (hlen : c.length ≤ N') (hu : InK n N u) : InK n (N' + N) (c ++ u) := by
  obtain ⟨h1, ⟨r, hr⟩, h3⟩ := hu
  refine ⟨?_, ⟨r, List.mem_append_right _ hr⟩, by simp only [List.length_append]; omega⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hc x hx
  · exact h1 x hx

/-! ## Hemispheres -/

variable [NeZero p]

/-- The map `σ_d` on the chains on cells. -/
noncomputable abbrev sig (d : ℕ) : CChain p →ₗ[ZMod p] CChain p := sigma shift d

variable (n)

/-- The product by the path `0`, `E = ∑_{k < n} [k, 0]`, on the left. -/
noncomputable def preE : CChain p →ₗ[ZMod p] CChain p :=
  ∑ k : Fin n, pre [.edge (k : ℕ) 0]

/-- The chains `q_d` of the paper: `q_0 = E`, `q_{d+1} = E (σ_d q_d)`. -/
noncomputable def q : ℕ → CChain p
  | 0 => preE n (Finsupp.single [] 1)
  | d + 1 => preE n (sig d (q d))

/-- The hemispheres `h_d = ∂ q_d + σ_{d-1} q_{d-1}` of the paper, with
`σ_{-1} q_{-1} = 1`, the empty cell. -/
noncomputable def hemi : ℕ → CChain p
  | 0 => bdL (q n 0) + Finsupp.single [] 1
  | d + 1 => bdL (q n (d + 1)) + sig d (q n d)

omit [NeZero p] in
theorem preE_apply (x : CChain p) : preE n x = ∑ k : Fin n, pre [.edge (k : ℕ) 0] x :=
  LinearMap.sum_apply _ _ _

omit [NeZero p] in
/-- The product rule for the product by the path `E`: `∂ (E x) = v x - x - E ∂ x`, with `v`
the end `(n, 0)` of `E` (the point `point n 0`). -/
theorem bdL_preE (x : CChain p) :
    bdL (preE n x) = pre (point n 0) x - x - preE n (bdL x) := by
  rw [preE_apply, map_sum]
  simp only [bdL_pre_edge]
  rw [Finset.sum_sub_distrib, ← preE_apply,
    Fin.sum_univ_eq_sum_range (fun k => pre (point (k + 1) 0) x - pre (point k 0) x),
    Finset.sum_range_sub (fun k => pre (point k (0 : ZMod p)) x), pre_point_zero]

omit [NeZero p] in
theorem preE_zero : preE (p := p) 0 = 0 := by
  simp [preE]

theorem q_zero_left (d : ℕ) : q (p := p) 0 d = 0 := by
  cases d <;> simp [q, preE_zero]

variable {n} in
/-- `∂` commutes with `σ_d`. -/
theorem bdL_sig (d : ℕ) (x : CChain p) : bdL (sig d x) = sig d (bdL x) :=
  sigma_comm bdL (fun a y => bdL_act a y) d x

/-- `h_0 = v`, the end of the path `0`. -/
theorem hemi_zero (hn : 0 < n) : hemi n 0 = Finsupp.single [.vertex n 0] (1 : ZMod p) := by
  simp only [hemi, q, bdL_preE, bdL_single_one, bd, map_zero, sub_zero, sub_add_cancel,
    pre_single, List.append_nil, point_of_ne hn.ne']

/-- `σ_d ∂ q_d = σ_d h_d` (Lemma "Hemispheres" (b)). -/
theorem sig_bd_q (d : ℕ) : sig d (bdL (q (p := p) n d)) = sig d (hemi n d) := by
  cases d with
  | zero =>
    show sig 0 (bdL (q n 0)) = sig 0 (bdL (q n 0) + Finsupp.single [] 1)
    rw [map_add, sigma_fixed 0 [] (fun _ => rfl) 1, add_zero]
  | succ d =>
    show sig (d + 1) (bdL (q n (d + 1))) = sig (d + 1) (bdL (q n (d + 1)) + sig d (q n d))
    rw [map_add, sigma_succ_sigma isAct_shift, add_zero]

/-- `∂ h_{d+1} = σ_d h_d` (Lemma "Hemispheres" (a)). -/
theorem bd_hemi (d : ℕ) : bdL (hemi (p := p) n (d + 1)) = sig d (hemi n d) := by
  show bdL (bdL (q n (d + 1)) + sig d (q n d)) = sig d (hemi n d)
  rw [map_add, bdL_bdL, zero_add, bdL_sig, sig_bd_q]

/-- `h_{d+1} = v (σ_d q_d) - E (σ_d h_d)` (Lemma "Hemispheres" (b)). -/
theorem hemi_succ (d : ℕ) :
    hemi (p := p) n (d + 1) = pre [.vertex n 0] (sig d (q n d)) - preE n (sig d (hemi n d)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · show bdL (q 0 (d + 1)) + sig d (q 0 d) = _
    simp [q_zero_left, preE_zero]
  · show bdL (preE n (sig d (q n d))) + sig d (q n d) = _
    rw [bdL_preE, bdL_sig, sig_bd_q, point_of_ne hn.ne', sub_right_comm, sub_add_cancel]

/-! ## The cells of the hemispheres -/

/-- All the cells of the chain `x` satisfy `P`. -/
def SuppIn (P : Cell p → Prop) (x : CChain p) : Prop := ∀ c ∈ x.support, P c

omit [NeZero p] in
theorem suppIn_zero (P : Cell p → Prop) : SuppIn P 0 := by
  intro c hc; simp at hc

omit [NeZero p] in
theorem suppIn_add {P : Cell p → Prop} {x y : CChain p} (hx : SuppIn P x) (hy : SuppIn P y) :
    SuppIn P (x + y) := fun _ hc => (mem_support_add hc).elim (hx _) (hy _)

omit [NeZero p] in
theorem suppIn_sub {P : Cell p → Prop} {x y : CChain p} (hx : SuppIn P x) (hy : SuppIn P y) :
    SuppIn P (x - y) := fun _ hc => (mem_support_sub hc).elim (hx _) (hy _)

omit [NeZero p] in
theorem suppIn_single {P : Cell p → Prop} {c : Cell p} (hc : P c) (b : ZMod p) :
    SuppIn P (Finsupp.single c b) := fun _ h => (mem_support_single h) ▸ hc

omit [NeZero p] in
theorem suppIn_pre {P P' : Cell p → Prop} {u : Cell p} {x : CChain p} (hx : SuppIn P x)
    (h : ∀ c, P c → P' (u ++ c)) : SuppIn P' (pre u x) := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := mem_support_pre hf
  exact h c (hx c hc)

omit [NeZero p] in
theorem suppIn_act {P : Cell p → Prop} (hP : ∀ a c, P c → P (shift a c)) (a : ZMod p)
    {x : CChain p} (hx : SuppIn P x) : SuppIn P (act a x) := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := exists_of_mem_support_mapDomain hf
  exact hP a c (hx c hc)

omit [NeZero p] in
theorem suppIn_sum {P : Cell p → Prop} {ι : Type*} (s : Finset ι) (g : ι → CChain p)
    (h : ∀ i ∈ s, SuppIn P (g i)) : SuppIn P (∑ i ∈ s, g i) :=
  Finset.sum_induction g (SuppIn P) (fun _ _ => suppIn_add) (suppIn_zero P) h

variable {n} in
theorem suppIn_sig {P : Cell p → Prop} (hP : ∀ a c, P c → P (shift a c)) (d : ℕ)
    {x : CChain p} (hx : SuppIn P x) : SuppIn P (sig d x) := by
  show SuppIn P (sigma shift d x)
  unfold sigma
  split_ifs
  · rw [LinearMap.sum_apply]
    exact suppIn_sum _ _ (fun a _ => suppIn_act hP a hx)
  · rw [LinearMap.sub_apply, LinearMap.id_apply]
    exact suppIn_sub (suppIn_act hP 1 hx) hx

omit [NeZero p] in
theorem suppIn_preE {P P' : Cell p → Prop} {x : CChain p} (hx : SuppIn P x)
    (h : ∀ k < n, ∀ c, P c → P' (.edge k 0 :: c)) : SuppIn P' (preE n x) := by
  rw [preE_apply]
  exact suppIn_sum _ _ (fun k _ => suppIn_pre hx (fun c hc => h k k.2 c hc))

omit [NeZero p] in
theorem isIn_shift (a : ZMod p) (x : Factor p) : (x.shift a).IsIn n ↔ x.IsIn n := by
  cases x <;> rfl

omit [NeZero p] in
theorem forall_isIn_shift (a : ZMod p) {c : Cell p} (h : ∀ x ∈ c, x.IsIn n) :
    ∀ x ∈ shift a c, x.IsIn n := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact (isIn_shift n a x).mpr (h x hx)

/-- The cells of `q_d`: `d + 1` factors, all edges of the star. -/
def PQ (d : ℕ) (c : Cell p) : Prop := (∀ x ∈ c, x.IsIn n) ∧ dim c = d + 1 ∧ c.length ≤ d + 1

/-- The cells of `h_d`: cells of K with `d + 1` factors and `d` edges. -/
def PH (d : ℕ) (c : Cell p) : Prop := InK n (d + 1) c ∧ dim c = d

omit [NeZero p] in
theorem pQ_shift (d : ℕ) (a : ZMod p) (c : Cell p) (h : PQ n d c) : PQ n d (shift a c) :=
  ⟨forall_isIn_shift n a h.1, by rw [dim_shift]; exact h.2.1, by
    rw [shift, List.length_map]; exact h.2.2⟩

omit [NeZero p] in
theorem pH_shift (d : ℕ) (a : ZMod p) (c : Cell p) (h : PH n d c) : PH n d (shift a c) := by
  obtain ⟨⟨h1, ⟨r, hr⟩, h3⟩, h4⟩ := h
  refine ⟨⟨forall_isIn_shift n a h1, ⟨r + a, ?_⟩, ?_⟩, ?_⟩
  · exact List.mem_map_of_mem (f := Factor.shift a) hr
  · rw [shift, List.length_map]; exact h3
  · rw [dim_shift]; exact h4

theorem suppIn_q (d : ℕ) : SuppIn (PQ n d) (q (p := p) n d) := by
  induction d with
  | zero =>
    refine suppIn_preE n (P := fun c => c = []) (suppIn_single (P := fun c => c = []) rfl 1) ?_
    rintro k hk c rfl
    exact ⟨by simpa [Factor.IsIn] using hk, by rw [dim_cons_edge]; rfl, by simp⟩
  | succ d ih =>
    refine suppIn_preE n (suppIn_sig (pQ_shift n d) d ih) ?_
    rintro k hk c ⟨h1, h2, h3⟩
    refine ⟨?_, by rw [dim_cons_edge, h2], by simp [h3]⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hk
    · exact h1 x hx

theorem suppIn_hemi (hn : 0 < n) (d : ℕ) : SuppIn (PH n d) (hemi (p := p) n d) := by
  induction d with
  | zero =>
    rw [hemi_zero n hn]
    refine suppIn_single ⟨⟨?_, ⟨0, by simp⟩, by simp⟩, by simp [dim, Factor.isEdge]⟩ 1
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨hn, le_rfl⟩
  | succ d ih =>
    rw [hemi_succ]
    refine suppIn_sub (suppIn_pre (suppIn_sig (pQ_shift n d) d (suppIn_q n d)) ?_)
      (suppIn_preE n (suppIn_sig (pH_shift n d) d ih) ?_)
    · rintro c ⟨h1, h2, h3⟩
      have hv : InK n 1 [Factor.vertex n (0 : ZMod p)] :=
        ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨hn, le_rfl⟩, ⟨0, by simp⟩, by simp⟩
      refine ⟨inK_mono (inK_append_left hv h1 h3) (by omega), by
        rw [List.singleton_append, dim_cons_vertex, h2]⟩
    · rintro k hk c ⟨hc, h4⟩
      have he : ∀ x ∈ [Factor.edge k (0 : ZMod p)], x.IsIn n := fun x hx => by
        rw [List.mem_singleton.mp hx]; exact hk
      refine ⟨inK_mono (inK_append_right he (le_refl 1) hc) (by omega), by
        rw [dim_cons_edge, h4]⟩

/-- The cells of `h_d` are cells of K with `d + 1` factors and `d` edges (Lemma
"Hemispheres" (c)). -/
theorem mem_support_hemi (hn : 0 < n) (d : ℕ) {c : Cell p} (hc : c ∈ (hemi n d).support) :
    InK n (d + 1) c ∧ dim c = d := by
  exact suppIn_hemi n hn d c hc

end Lax131068Proofs.CellChains

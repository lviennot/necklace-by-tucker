import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lax131068.ZpTucker

/-!
# Splitting a necklace between a prime number of thieves

For a prime number `p` of thieves, the proof follows F. Meunier, *Simplotopal maps and necklace
splitting*, Discrete Mathematics 323 (2014), with the Tucker lemma for `ℤ_p`. The factors of a
cell are cuts: the vertex at distance `k` on the path `r` is a cut before the bead `k`, with the
thief `r`, and an edge is a cut that moves across a bead. A bead is given to the thief of the first
cut after it. A cell thus gives a nonempty set `owners` of thieves to each bead, and a choice of
one thief for each bead corresponds to a vertex of the cell. For each type, the winner of a choice
is the thief with the most beads of this type, ties being broken by the first bead. The label of a
cell is computed from the sets of winners of its choices: its first component is a barycentre in
`ℤ_p` of the first set that is not full, where `p` prime is used, and its second component is the
sum of the sizes of the sets minus one. By the Tucker lemma, all sets are full for some cell, and a
count of the beads that have several possible owners shows that some choice is fair
(`fair_choice`).

The beads are the integers `b < n`, and a necklace is a map `c : ℕ → Fin t`, whose values at
`b ≥ n` are ignored.
-/

namespace Lax131068Proofs.NecklacePrime

open Lax131068.StarComplex Finset
open scoped Classical

/-! ## Barycentres in `ZMod p` -/

section Barycentre

variable {p : ℕ} [Fact p.Prime]

/-- A proper subset of `ZMod p` has fewer than `p` elements. -/
theorem card_lt_p {S : Finset (ZMod p)} (h : S ≠ univ) : #S < p := by
  have := card_lt_card (ssubset_univ_iff.mpr h)
  rwa [card_univ, ZMod.card] at this

/-- The barycentre of a set of elements of `ZMod p`. -/
noncomputable def bary (S : Finset (ZMod p)) : ZMod p := (∑ x ∈ S, x) / (#S : ZMod p)

/-- The barycentre commutes with the translations, for a nonempty proper subset. -/
theorem bary_shift (S : Finset (ZMod p)) (k : ZMod p) (h0 : S.Nonempty) (h1 : S ≠ univ) :
    bary (S.image (· + k)) = bary S + k := by
  have hinj : Function.Injective (· + k : ZMod p → ZMod p) := add_left_injective k
  have hc : (#S : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h0.card_pos (card_lt_p h1)
  unfold bary
  rw [card_image_of_injective _ hinj, sum_image (fun x _ y _ h => hinj h), sum_add_distrib,
    sum_const, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hc]

end Barycentre

/-! ## Owners of the beads -/

section Owners

variable {p : ℕ}

/-- The thieves who can have the bead `b`. -/
def owners : Cell p → ℕ → Finset (ZMod p)
  | [], _ => ∅
  | .vertex k r :: s, b => if b < k then {r} else owners s b
  | .edge k r :: s, b => if b < k then {r} else if b = k then insert r (owners s b) else owners s b

/-- Some factor of the cell is the end of a path. -/
def Full (n : ℕ) (s : Cell p) : Prop := ∃ r, Factor.vertex n r ∈ s

/-- The owners only depend monotonically on the end of the cell. -/
theorem owners_append_mono (u : Cell p) {s s' : Cell p} {b : ℕ} (h : owners s b ⊆ owners s' b) :
    owners (u ++ s) b ⊆ owners (u ++ s') b := by
  induction u with
  | nil => exact h
  | cons x u ih =>
    cases x with
    | vertex k r =>
      simp only [List.cons_append, owners]
      split_ifs
      · exact Subset.refl _
      · exact ih
    | edge k r =>
      simp only [List.cons_append, owners]
      split_ifs
      · exact Subset.refl _
      · exact insert_subset_insert _ ih
      · exact ih

/-- Replacing an edge by one of its ends removes owners. -/
theorem owners_point_sub (k : ℕ) (r : ZMod p) (v : Cell p) (b : ℕ) :
    owners (point k r ++ v) b ⊆ owners (.edge k r :: v) b ∧
      owners (point (k + 1) r ++ v) b ⊆ owners (.edge k r :: v) b := by
  constructor
  · unfold point
    split_ifs with hk
    · subst hk
      simp only [List.nil_append, owners]
      split_ifs <;> first | omega | exact subset_insert _ _ | exact Subset.refl _
    · simp only [List.cons_append, List.nil_append, owners]
      split_ifs <;> first | omega | exact subset_insert _ _ | exact Subset.refl _
  · simp only [point, Nat.add_one_ne_zero, if_false, List.cons_append, List.nil_append, owners]
    split_ifs <;> first | omega | exact Subset.refl _ | simp

/-- The owners for a facet are owners for the cell. -/
theorem owners_facet {f s : Cell p} (hf : IsFacet f s) (b : ℕ) : owners f b ⊆ owners s b := by
  obtain ⟨u, v, k, r, rfl, rfl | rfl⟩ := hf <;>
  · rw [List.append_assoc, List.append_assoc]
    apply owners_append_mono
    first
      | exact (owners_point_sub k r v b).1
      | exact (owners_point_sub k r v b).2

/-- The owners for a shifted cell. -/
theorem owners_shift (z : ZMod p) (s : Cell p) (b : ℕ) :
    owners (shift z s) b = (owners s b).image (· + z) := by
  induction s with
  | nil => simp [shift, owners]
  | cons x s ih =>
    simp only [shift] at ih ⊢
    cases x with
    | vertex k r =>
      simp only [List.map_cons, Factor.shift, owners]
      split_ifs <;> simp [ih]
    | edge k r =>
      simp only [List.map_cons, Factor.shift, owners]
      split_ifs <;> simp [ih, image_insert]

/-- Each bead has an owner, for a cell of `K`. -/
theorem owners_nonempty {n : ℕ} {s : Cell p} (fs : Full n s) {b : ℕ} (hb : b < n) :
    (owners s b).Nonempty := by
  induction s with
  | nil => obtain ⟨r, hr⟩ := fs; simp at hr
  | cons x s ih =>
    obtain ⟨r, hr⟩ := fs
    rcases List.mem_cons.mp hr with hx | hs
    · subst hx; simp [owners, hb]
    · have ih := ih ⟨r, hs⟩
      cases x with
      | vertex k r' =>
        simp only [owners]
        split_ifs
        · simp
        · exact ih
      | edge k r' =>
        simp only [owners]
        split_ifs
        · simp
        · simp
        · exact ih

/-- A facet of a cell of `K` is a cell of `K`. -/
theorem full_facet {n : ℕ} {f s : Cell p} (hf : IsFacet f s) (fs : Full n s) : Full n f := by
  obtain ⟨r', hr⟩ := fs
  obtain ⟨u, v, k, r, rfl, rfl | rfl⟩ := hf <;>
  · refine ⟨r', ?_⟩
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

/-- Adding a factor adds at most one owner in all. -/
theorem owners_cons_sum (n : ℕ) (x : Factor p) (s : Cell p) :
    ∑ b ∈ range n, (#(owners (x :: s) b) - 1) ≤ ∑ b ∈ range n, (#(owners s b) - 1) + 1 := by
  cases x with
  | vertex k r =>
    refine le_trans (sum_le_sum fun b _ => ?_) (Nat.le_add_right _ _)
    simp only [owners]
    split_ifs <;> simp
  | edge k r =>
    calc ∑ b ∈ range n, (#(owners (.edge k r :: s) b) - 1)
        ≤ ∑ b ∈ range n, ((#(owners s b) - 1) + if b = k then 1 else 0) := by
          refine sum_le_sum fun b _ => ?_
          rcases lt_trichotomy b k with h | rfl | h
          · simp [owners, h, h.ne]
          · have := card_insert_le r (owners s b)
            simp only [owners, lt_irrefl, if_false, if_true]
            omega
          · simp [owners, not_lt.mpr h.le, h.ne']
      _ ≤ _ := by
          rw [sum_add_distrib, sum_ite_eq']
          split_ifs <;> simp

/-- The number of extra owners of a cell of `K` is less than its number of factors. -/
theorem slack_le {n : ℕ} {s : Cell p} (fs : Full n s) :
    ∑ b ∈ range n, (#(owners s b) - 1) + 1 ≤ s.length := by
  induction s with
  | nil => obtain ⟨r, hr⟩ := fs; simp at hr
  | cons x s ih =>
    by_cases hx : ∃ r, x = .vertex n r
    · obtain ⟨r, rfl⟩ := hx
      rw [sum_eq_zero fun b hb => by simp [owners, mem_range.mp hb]]
      simp
    · have fs' : Full n s := by
        obtain ⟨r, hr⟩ := fs
        rcases List.mem_cons.mp hr with h | h
        · exact absurd ⟨r, h.symm⟩ hx
        · exact ⟨r, h⟩
      have := owners_cons_sum n x s
      have := ih fs'
      simp only [List.length_cons]
      omega

/-! ## From choices to cuts -/

/-- The owner of the bead `b` for a list of cuts (position, thief): the thief of the first cut
after the bead. -/
def owner : List (ℕ × ZMod p) → ℕ → ZMod p
  | [], _ => 0
  | x :: v, b => if b < x.1 then x.2 else owner v b

/-- The owner changes only at the position of a cut. -/
theorem owner_cut (v : List (ℕ × ZMod p)) (b : ℕ) (h : owner v b ≠ owner v (b + 1)) :
    b + 1 ∈ v.map Prod.fst := by
  induction v with
  | nil => simp [owner] at h
  | cons x v ih =>
    simp only [owner] at h
    simp only [List.map_cons, List.mem_cons]
    rcases lt_trichotomy (b + 1) x.1 with h1 | h1 | h1
    · rw [if_pos (by omega), if_pos h1] at h
      exact absurd rfl h
    · exact Or.inl h1
    · rw [if_neg (by omega), if_neg (by omega)] at h
      exact Or.inr (ih h)

/-- A choice of owners on the beads of `B` is realized by cuts, one for each factor of the cell. -/
theorem realize {n : ℕ} (s : Cell p) (a : ℕ → ZMod p) (B : ℕ → Prop)
    (aB : ∀ b, B b → a b ∈ owners s b) :
    ∃ v : List (ℕ × ZMod p), v.length = s.length ∧ (Full n s → n ∈ v.map Prod.fst) ∧
      ∀ b, B b → owner v b = a b := by
  induction s generalizing B with
  | nil =>
    exact ⟨[], rfl, fun ⟨r, hr⟩ => by simp at hr, fun b hb => by simpa [owners] using aB b hb⟩
  | cons x s ih =>
    cases x with
    | vertex k r =>
      obtain ⟨v, sv, fv, ov⟩ := ih (fun b => B b ∧ k ≤ b) fun b ⟨hb, kb⟩ => by
        have := aB b hb
        simp only [owners, if_neg (by omega : ¬ b < k)] at this
        exact this
      refine ⟨(k, r) :: v, by simp [sv], fun ⟨r', hr'⟩ => ?_, fun b hb => ?_⟩
      · rcases List.mem_cons.mp hr' with h | h
        · cases h
          simp
        · simp [fv ⟨r', h⟩]
      · simp only [owner]
        split_ifs with h
        · have := aB b hb
          simp only [owners, if_pos h, mem_singleton] at this
          exact this.symm
        · exact ov b ⟨hb, by omega⟩
    | edge k r =>
      obtain ⟨v, sv, fv, ov⟩ :=
        ih (fun b => B b ∧ (if B k ∧ a k = r then k + 1 else k) ≤ b) fun b ⟨hb, kb⟩ => by
          have := aB b hb
          have hk : k ≤ b := by split_ifs at kb <;> omega
          simp only [owners, if_neg (by omega : ¬ b < k)] at this
          split_ifs at this with hbk
          · subst hbk
            rcases mem_insert.mp this with h | h
            · rw [if_pos ⟨hb, h⟩] at kb
              omega
            · exact h
          · exact this
      refine ⟨((if B k ∧ a k = r then k + 1 else k), r) :: v, by simp [sv], fun ⟨r', hr'⟩ => ?_,
        fun b hb => ?_⟩
      · rcases List.mem_cons.mp hr' with h | h
        · cases h
        · simp [fv ⟨r', h⟩]
      · simp only [owner]
        by_cases hc : B k ∧ a k = r
        · simp only [if_pos hc]
          split_ifs with h
          · by_cases hbk : b < k
            · have := aB b hb
              simp only [owners, if_pos hbk, mem_singleton] at this
              exact this.symm
            · have : b = k := by omega
              subst this
              exact hc.2.symm
          · exact ov b ⟨hb, by rw [if_pos hc]; omega⟩
        · simp only [if_neg hc]
          split_ifs with h
          · have := aB b hb
            simp only [owners, if_pos h, mem_singleton] at this
            exact this.symm
          · exact ov b ⟨hb, by rw [if_neg hc]; omega⟩

/-- Cuts with a cut at the end `n` give fewer changes of owner than cuts. -/
theorem owner_cuts {n : ℕ} (v : List (ℕ × ZMod p)) (nv : n ∈ v.map Prod.fst) :
    #{i ∈ range (n - 1) | owner v i ≠ owner v (i + 1)} < v.length := by
  calc #{i ∈ range (n - 1) | owner v i ≠ owner v (i + 1)}
      ≤ #((v.map Prod.fst).toFinset.filter (· < n)) := by
        apply card_le_card_of_injOn (· + 1)
        · intro i hi
          simp only [mem_coe, mem_filter, mem_range] at hi
          simp only [mem_coe, mem_filter, List.mem_toFinset]
          exact ⟨owner_cut v i hi.2, by omega⟩
        · intro i _ j _ h
          simpa using h
    _ < #(v.map Prod.fst).toFinset := by
        apply card_lt_card
        rw [filter_ssubset]
        exact ⟨n, List.mem_toFinset.mpr nv, by simp⟩
    _ ≤ v.length := by simpa using List.toFinset_card_le (v.map Prod.fst)

end Owners

/-! ## A prime number of thieves -/

section Prime

variable {p : ℕ} (n : ℕ) {t : ℕ} (c : ℕ → Fin t)

/-- Choices of an owner for each bead. -/
def choice (s : Cell p) (a : ℕ → ZMod p) : Prop := ∀ b < n, a b ∈ owners s b

/-- Number of beads of type `k` of the thief `r`. -/
def share (a : ℕ → ZMod p) (k : Fin t) (r : ZMod p) : ℕ := #{b ∈ range n | c b = k ∧ a b = r}

/-- The thief `r` has the most beads of type `k`. -/
def is_max (a : ℕ → ZMod p) (k : Fin t) (r : ZMod p) : Prop :=
  ∀ r', share n c a k r' ≤ share n c a k r

/-- `r` is the winner for the type `k`: the owner of the first bead of type `k` whose owner has
the most beads of type `k`. -/
def wins (a : ℕ → ZMod p) (k : Fin t) (r : ZMod p) : Prop :=
  ∃ b < n, c b = k ∧ a b = r ∧ is_max n c a k r ∧ ∀ b' < b, c b' = k → ¬ is_max n c a k (a b')

/-- The winners for the type `k` of the choices of a cell. -/
noncomputable def winners [Fact p.Prime] (s : Cell p) (k : Fin t) : Finset (ZMod p) :=
  univ.filter fun r => ∃ a, choice n s a ∧ wins n c a k r

/-- The shifts by `x` and `-x` cancel. -/
theorem shift_neg_shift (x : ZMod p) (s : Cell p) : shift (-x) (shift x s) = s := by
  simp only [shift, List.map_map]
  conv_rhs => rw [← List.map_id s]
  apply List.map_congr_left
  intro f _
  cases f <;> simp [Factor.shift]

/-- Some bead has the type `k`. -/
def used (k : Fin t) : Prop := ∃ b < n, c b = k

/-- The number of beads of type `k` that the thief `r` can have. -/
def may (s : Cell p) (k : Fin t) (r : ZMod p) : ℕ := #{b ∈ range n | c b = k ∧ r ∈ owners s b}

/-- The number of extra owners of the beads of type `k`. -/
def slack (s : Cell p) (k : Fin t) : ℕ := ∑ b ∈ range n with c b = k, (#(owners s b) - 1)

variable [Fact p.Prime]

/-- The winners increase with the owners. -/
theorem winners_sub {s s' : Cell p} (k : Fin t) (h : ∀ b, owners s b ⊆ owners s' b) :
    winners n c s k ⊆ winners n c s' k := by
  intro r hr
  simp only [winners, mem_filter, mem_univ, true_and] at hr ⊢
  obtain ⟨a, ca, wa⟩ := hr
  exact ⟨a, fun b hb => h b (ca b hb), wa⟩

/-- The shifted winners are winners of the shifted cell. -/
theorem winners_shift_sub (y : ZMod p) (s : Cell p) (k : Fin t) :
    (winners n c s k).image (· + y) ⊆ winners n c (shift y s) k := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hr'
  simp only [winners, mem_filter, mem_univ, true_and] at hr ⊢
  obtain ⟨a, ca, b, hb, cb, ab, ta, fb⟩ := hr
  have share_y : ∀ r', share n c (fun b => a b + y) k (r' + y) = share n c a k r' := by
    intro r'
    unfold share
    congr 1
    apply filter_congr
    intro b _
    simp
  have max_y : ∀ r', is_max n c (fun b => a b + y) k (r' + y) ↔ is_max n c a k r' := by
    intro r'
    constructor
    · intro h r2
      rw [← share_y, ← share_y]
      exact h _
    · intro h r2
      rw [← sub_add_cancel r2 y, share_y, share_y]
      exact h _
  refine ⟨fun b => a b + y, fun b' hb' => ?_, b, hb, cb, by simp [ab], (max_y r).2 ta,
    fun b' hb' cb' => ?_⟩
  · rw [owners_shift]
    exact mem_image_of_mem _ (ca b' hb')
  · show ¬ is_max n c (fun b => a b + y) k (a b' + y)
    rw [max_y]
    exact fb b' hb' cb'

/-- The winners of a shifted cell. -/
theorem winners_shift (x : ZMod p) (s : Cell p) (k : Fin t) :
    winners n c (shift x s) k = (winners n c s k).image (· + x) := by
  refine Subset.antisymm (fun r hr => ?_) (winners_shift_sub n c x s k)
  have := winners_shift_sub n c (-x) (shift x s) k (mem_image_of_mem (· + -x) hr)
  rw [shift_neg_shift] at this
  exact mem_image.mpr ⟨r + -x, this, by simp⟩

/-- A used type has a winner, for a cell of `K`. -/
theorem winners_nonempty {s : Cell p} {k : Fin t} (fs : Full n s) (uk : used n c k) :
    (winners n c s k).Nonempty := by
  obtain ⟨b0, hb0, cb0⟩ := uk
  let a : ℕ → ZMod p := fun b => if h : b < n then (owners_nonempty fs h).choose else 0
  have ca : choice n s a := fun b hb => by
    simp only [a, dif_pos hb]
    exact (owners_nonempty fs hb).choose_spec
  obtain ⟨r0, -, r0max⟩ := exists_max_image univ (share n c a k) univ_nonempty
  have hpos : 0 < share n c a k r0 :=
    lt_of_lt_of_le (card_pos.mpr ⟨b0, by simp [hb0, cb0]⟩) (r0max (a b0) (mem_univ _))
  obtain ⟨b1, hb1⟩ := card_pos.mp hpos
  simp only [mem_filter, mem_range] at hb1
  have P1 : ∃ b, b < n ∧ c b = k ∧ is_max n c a k (a b) :=
    ⟨b1, hb1.1, hb1.2.1, by rw [hb1.2.2]; exact fun r => r0max r (mem_univ _)⟩
  have hm := Nat.find_spec P1
  refine ⟨a (Nat.find P1), ?_⟩
  simp only [winners, mem_filter, mem_univ, true_and]
  exact ⟨a, ca, Nat.find P1, hm.1, hm.2.1, rfl, hm.2.2,
    fun b' hb' cb' tb' => Nat.find_min P1 hb' ⟨by omega, cb', tb'⟩⟩

/-- The type `k` is used and some thief is not a winner for it. -/
def bad (s : Cell p) (k : Fin t) : Prop := used n c k ∧ winners n c s k ≠ univ

/-- The first component of the label of a cell: the barycentre of the winners for a bad type. -/
noncomputable def label (s : Cell p) : ZMod p :=
  if h : ∃ k, bad n c s k then bary (winners n c s h.choose) else 0

/-- The second component of the label of a cell: the sum over the used types of the number of
winners minus one. -/
noncomputable def label_rk (s : Cell p) : ℕ :=
  ∑ k ∈ univ.filter (used n c), (#(winners n c s k) - 1)

/-- The set of winners is full for a cell if and only if it is full for a shifted cell. -/
theorem winners_shift_univ (z : ZMod p) (s : Cell p) (k : Fin t) :
    winners n c (shift z s) k = univ ↔ winners n c s k = univ := by
  rw [winners_shift, ← card_eq_iff_eq_univ, ← card_eq_iff_eq_univ,
    card_image_of_injective _ (add_left_injective z)]

/-- The bad types of a shifted cell. -/
theorem bad_shift (z : ZMod p) (s : Cell p) : bad n c (shift z s) = bad n c s := by
  funext k
  exact propext (and_congr_right' (not_congr (winners_shift_univ n c z s k)))

/-- The label is equivariant, when every cell of `K` has a bad type. -/
theorem label_shift
    (h : ∀ s : Cell p, InK n (#(univ.filter (used n c)) * (p - 1) + 1) s → ∃ k, bad n c s k)
    {s : Cell p} (Ks : InK n (#(univ.filter (used n c)) * (p - 1) + 1) s) (z : ZMod p) :
    label n c (shift z s) = label n c s + z := by
  obtain ⟨k, hk⟩ := h s Ks
  unfold label
  rw [bad_shift]
  simp only [dif_pos (⟨k, hk⟩ : ∃ k, bad n c s k)]
  rw [winners_shift]
  have hs := (⟨k, hk⟩ : ∃ k, bad n c s k).choose_spec
  exact bary_shift _ _ (winners_nonempty n c Ks.2.1 hs.1) hs.2

/-- The second component of the label is less than the dimension bound, when every cell of `K`
has a bad type. -/
theorem label_rk_lt
    (h : ∀ s : Cell p, InK n (#(univ.filter (used n c)) * (p - 1) + 1) s → ∃ k, bad n c s k)
    {s : Cell p} (Ks : InK n (#(univ.filter (used n c)) * (p - 1) + 1) s) :
    label_rk n c s < #(univ.filter (used n c)) * (p - 1) := by
  obtain ⟨k0, u0, W0⟩ := h s Ks
  unfold label_rk
  rw [← smul_eq_mul, ← sum_const]
  apply sum_lt_sum
  · intro k _
    have := card_le_univ (winners n c s k)
    rw [ZMod.card] at this
    omega
  · refine ⟨k0, by simpa using u0, ?_⟩
    have h1 := card_lt_p W0
    have h2 := (winners_nonempty n c Ks.2.1 u0).card_pos
    omega

/-- For a facet, the label is the same, or its second component decreases. -/
theorem label_facet {s f : Cell p} (fs : Full n s) (hf : IsFacet f s) :
    label n c f = label n c s ∨ label_rk n c f < label_rk n c s := by
  have ff := full_facet hf fs
  have Wfs : ∀ k, winners n c f k ⊆ winners n c s k :=
    fun k => winners_sub n c k (owners_facet hf)
  by_cases e : ∀ k, used n c k → winners n c f k = winners n c s k
  · left
    have hb : bad n c f = bad n c s := by
      funext k
      apply propext
      simp only [bad]
      constructor <;> rintro ⟨uk, W⟩ <;> refine ⟨uk, ?_⟩ <;> simpa [e k uk] using W
    unfold label
    rw [hb]
    split_ifs with hk
    · rw [e _ hk.choose_spec.1]
    · rfl
  · right
    push Not at e
    obtain ⟨k0, u0, W0⟩ := e
    unfold label_rk
    apply sum_lt_sum
    · intro k _
      have := card_le_card (Wfs k)
      omega
    · refine ⟨k0, by simpa using u0, ?_⟩
      have h1 := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Wfs k0, W0⟩)
      have h2 := (winners_nonempty n c ff u0).card_pos
      omega

/-- By the Tucker lemma, some cell of `K` has no bad type. -/
theorem tucker_bad (hn : 0 < n) :
    ¬ ∀ s : Cell p, InK n (#(univ.filter (used n c)) * (p - 1) + 1) s → ∃ k, bad n c s k := by
  intro h
  obtain ⟨s, f, Ks, hf, hne, hle⟩ := Lax131068.ZpTucker.zp_tucker p n _
    (Fact.out : p.Prime).two_le hn (label n c) (label_rk n c)
    (fun s Ks z => label_shift n c h Ks z) (fun s Ks => label_rk_lt n c h Ks)
  rcases label_facet n c Ks.2.1 hf with e | e
  · exact hne e
  · omega

/-! ### Fair choices -/

section Fair

variable {s : Cell p} {k : Fin t} {C : ℕ}

omit [Fact p.Prime] in
/-- A choice gives the thief `r` some of the beads that it can have. -/
theorem share_sub {a : ℕ → ZMod p} (ca : choice n s a) (k : Fin t) (r : ZMod p) :
    {b ∈ range n | c b = k ∧ a b = r} ⊆ {b ∈ range n | c b = k ∧ r ∈ owners s b} := by
  intro b hb
  simp only [mem_filter, mem_range] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2 ▸ ca b hb.1⟩

omit [Fact p.Prime] in
/-- The share of a thief is at most the number of beads it can have. -/
theorem share_le {a : ℕ → ZMod p} (ca : choice n s a) (k : Fin t) (r : ZMod p) :
    share n c a k r ≤ may n c s k r :=
  card_le_card (share_sub n c ca k r)

omit [Fact p.Prime] in
/-- If the share of a thief is the number of beads it can have, it has all of them. -/
theorem share_eq {a : ℕ → ZMod p} (ca : choice n s a) (k : Fin t) (r : ZMod p)
    (h : share n c a k r = may n c s k r) :
    ∀ b < n, c b = k → r ∈ owners s b → a b = r := by
  have e := eq_of_subset_of_card_le (share_sub n c ca k r) (le_of_eq h.symm)
  intro b hb cb rb
  have : b ∈ ({b ∈ range n | c b = k ∧ a b = r} : Finset ℕ) := by
    rw [e]
    simp [hb, cb, rb]
  exact (mem_filter.mp this).2.2

/-- Sum over the thieves of the number of beads they can have. -/
theorem sum_may (fs : Full n s) (Ck : #{b ∈ range n | c b = k} = p * C) :
    ∑ r, may n c s k r = p * C + slack n c s k := by
  calc ∑ r, may n c s k r = ∑ b ∈ range n with c b = k, #(owners s b) := by
        unfold may
        simp only [card_filter]
        rw [sum_comm, sum_filter]
        refine sum_congr rfl fun b _ => ?_
        by_cases h : c b = k
        · simp [h]
        · simp [h]
    _ = ∑ b ∈ range n with c b = k, (1 + (#(owners s b) - 1)) := by
        refine sum_congr rfl fun b hb => ?_
        have := (owners_nonempty fs (mem_range.mp (mem_filter.mp hb).1)).card_pos
        omega
    _ = p * C + slack n c s k := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, Ck]
        rfl

/-- Sum over the thieves of their shares. -/
theorem sum_share (a : ℕ → ZMod p) (k : Fin t) :
    ∑ r, share n c a k r = #{b ∈ range n | c b = k} := by
  unfold share
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : c b = k <;> simp [h]

/-- Every thief is the winner of some choice. -/
theorem winner (Wk : winners n c s k = univ) (r : ZMod p) :
    ∃ a, choice n s a ∧ wins n c a k r ∧ is_max n c a k r := by
  have : r ∈ winners n c s k := Wk ▸ mem_univ r
  simp only [winners, mem_filter, mem_univ, true_and] at this
  obtain ⟨a, ca, wa⟩ := this
  have ta : is_max n c a k r := by
    obtain ⟨_, _, _, _, ta, _⟩ := wa
    exact ta
  exact ⟨a, ca, wa, ta⟩

/-- A thief with the most beads has at least its fair share. -/
theorem is_max_ge (Ck : #{b ∈ range n | c b = k} = p * C) {a : ℕ → ZMod p} {r : ZMod p}
    (ta : is_max n c a k r) : C ≤ share n c a k r := by
  have h := sum_le_sum fun r' (_ : r' ∈ (univ : Finset (ZMod p))) => ta r'
  rw [sum_share, Ck, sum_const, card_univ, ZMod.card, smul_eq_mul] at h
  exact Nat.le_of_mul_le_mul_left h (Fact.out : p.Prime).pos

/-- If a thief with the most beads can have only its fair share, the choice is fair. -/
theorem tight (Ck : #{b ∈ range n | c b = k} = p * C) {a : ℕ → ZMod p} {r : ZMod p}
    (ca : choice n s a) (ta : is_max n c a k r) (Mr : may n c s k r = C) :
    ∀ r', share n c a k r' = C := by
  have le : ∀ r' ∈ (univ : Finset (ZMod p)), share n c a k r' ≤ C := fun r' _ =>
    (ta r').trans ((share_le n c ca k r).trans Mr.le)
  have hs : ∑ r', share n c a k r' = ∑ _r' : ZMod p, C := by
    rw [sum_share, Ck, sum_const, card_univ, ZMod.card, smul_eq_mul]
  intro r'
  exact (sum_eq_sum_iff_of_le le).mp hs r' (mem_univ _)

/-- Every thief can have at least its fair share. -/
theorem may_ge (Wk : winners n c s k = univ) (Ck : #{b ∈ range n | c b = k} = p * C)
    (r : ZMod p) : C ≤ may n c s k r := by
  obtain ⟨a, ca, -, ta⟩ := winner n c Wk r
  exact (is_max_ge n c Ck ta).trans (share_le n c ca k r)

/-- At most one thief can have only its fair share. -/
theorem tight_uniq (Wk : winners n c s k = univ) (Ck : #{b ∈ range n | c b = k} = p * C)
    {r r' : ZMod p} (Mr : may n c s k r = C) (Mr' : may n c s k r' = C) : r = r' := by
  have first : ∀ (a : ℕ → ZMod p) (b b' : ℕ), (∀ r, share n c a k r = C) →
      (∀ b' < b, c b' = k → ¬ is_max n c a k (a b')) → c b' = k → b ≤ b' := by
    intro a b b' cC fb cb'
    by_contra hlt
    push Not at hlt
    exact fb b' hlt cb' fun r2 => by rw [cC, cC]
  obtain ⟨a, ca, ⟨b, hb, cb, ab, _, fb⟩, ta⟩ := winner n c Wk r
  obtain ⟨a', ca', ⟨b', hb', cb', ab', _, fb'⟩, ta'⟩ := winner n c Wk r'
  have cC := tight n c Ck ca ta Mr
  have cC' := tight n c Ck ca' ta' Mr'
  have eb : b = b' := le_antisymm (first a b b' cC fb cb') (first a' b' b cC' fb' cb)
  subst eb
  have := share_eq n c ca' k r ((cC' r).trans Mr.symm) b hb cb (ab ▸ ca b hb)
  exact this.symm.trans ab'

/-- If all thieves are winners, there are at least `p - 1` extra owners. -/
theorem slack_ge (fs : Full n s) (Wk : winners n c s k = univ)
    (Ck : #{b ∈ range n | c b = k} = p * C) : p - 1 ≤ slack n c s k := by
  have one : #(univ.filter fun r => may n c s k r = C) ≤ 1 :=
    card_le_one.mpr fun r hr r' hr' =>
      tight_uniq n c Wk Ck (mem_filter.mp hr).2 (mem_filter.mp hr').2
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (ZMod p)))
    (fun r => may n c s k r = C)
  rw [card_univ, ZMod.card] at hsplit
  have h1 := sum_filter_add_sum_filter_not (univ : Finset (ZMod p))
    (fun r => may n c s k r = C) (may n c s k)
  have h2 : ∑ r ∈ univ with may n c s k r = C, may n c s k r =
      #(univ.filter fun r => may n c s k r = C) * C := by
    rw [sum_congr rfl fun r hr => (mem_filter.mp hr).2, sum_const, smul_eq_mul]
  have h3 : #(univ.filter fun r => ¬ may n c s k r = C) * (C + 1) ≤
      ∑ r ∈ univ with ¬ may n c s k r = C, may n c s k r := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun r hr => by
      have := may_ge n c Wk Ck r
      have := (mem_filter.mp hr).2
      omega
  rw [sum_may n c fs Ck] at h1
  have hp : p * C = #(univ.filter fun r => may n c s k r = C) * C +
      #(univ.filter fun r => ¬ may n c s k r = C) * C := by
    rw [← add_mul, hsplit]
  rw [mul_add, mul_one] at h3
  omega

/-- If there are at most `p - 1` extra owners, some choice is fair. -/
theorem fair_choice (fs : Full n s) (Wk : winners n c s k = univ)
    (Ck : #{b ∈ range n | c b = k} = p * C) (sl : slack n c s k ≤ p - 1) :
    ∃ a, choice n s a ∧ ∀ r, share n c a k r = C := by
  by_cases h : ∃ r, may n c s k r = C
  · obtain ⟨r, Mr⟩ := h
    obtain ⟨a, ca, -, ta⟩ := winner n c Wk r
    exact ⟨a, ca, tight n c Ck ca ta Mr⟩
  · push Not at h
    have le : ∑ _r : ZMod p, (C + 1) ≤ ∑ r, may n c s k r :=
      sum_le_sum fun r _ => by
        have := may_ge n c Wk Ck r
        have := h r
        omega
    rw [sum_const, card_univ, ZMod.card, smul_eq_mul, sum_may n c fs Ck, mul_add, mul_one] at le
    have := (Fact.out : p.Prime).pos
    omega

end Fair

/-! ### Fair splitting -/

/-- A cell of `K` with no bad type gives cuts that split the necklace fairly. -/
theorem fair_vertex (div : ∀ k, p ∣ #{b ∈ range n | c b = k}) (s : Cell p)
    (Ks : InK n (#(univ.filter (used n c)) * (p - 1) + 1) s)
    (Ws : ∀ k, used n c k → winners n c s k = univ) :
    ∃ v : List (ℕ × ZMod p), v.length ≤ #(univ.filter (used n c)) * (p - 1) + 1 ∧
      n ∈ v.map Prod.fst ∧
      ∀ k r, #{b ∈ range n | c b = k ∧ owner v b = r} = #{b ∈ range n | c b = k} / p := by
  obtain ⟨-, fs, sM⟩ := Ks
  set U := univ.filter (used n c) with hU
  have Ck : ∀ k, #{b ∈ range n | c b = k} = p * (#{b ∈ range n | c b = k} / p) :=
    fun k => (Nat.mul_div_cancel' (div k)).symm
  have sl_ge : ∀ k, used n c k → p - 1 ≤ slack n c s k :=
    fun k uk => slack_ge n c fs (Ws k uk) (Ck k)
  have sl_sum : ∑ k ∈ U, slack n c s k ≤ #U * (p - 1) := by
    have h1 : ∑ k ∈ U, slack n c s k ≤ ∑ k, slack n c s k := sum_le_sum_of_subset (subset_univ U)
    have h2 : ∑ k, slack n c s k = ∑ b ∈ range n, (#(owners s b) - 1) := sum_fiberwise _ _ _
    have h3 := slack_le fs
    omega
  have sl_le : ∀ k, used n c k → slack n c s k ≤ p - 1 := by
    intro k uk
    have hk : k ∈ U := by simpa [hU] using uk
    have h1 := add_sum_erase U (slack n c s) hk
    have h2 : ∑ k' ∈ U.erase k, (p - 1) ≤ ∑ k' ∈ U.erase k, slack n c s k' :=
      sum_le_sum fun k' hk' => sl_ge k' (by simpa [hU] using (mem_erase.mp hk').2)
    rw [sum_const, card_erase_of_mem hk, smul_eq_mul] at h2
    have h3 : #U * (p - 1) = (#U - 1) * (p - 1) + (p - 1) := by
      obtain ⟨m, hm⟩ : ∃ m, #U = m + 1 := ⟨#U - 1, by have := card_pos.mpr ⟨k, hk⟩; omega⟩
      rw [hm, Nat.add_sub_cancel, add_mul, one_mul]
    omega
  have ch : ∀ k, ∃ a : ℕ → ZMod p, used n c k →
      choice n s a ∧ ∀ r, share n c a k r = #{b ∈ range n | c b = k} / p := by
    intro k
    by_cases uk : used n c k
    · obtain ⟨a, ca, aC⟩ := fair_choice n c fs (Ws k uk) (Ck k) (sl_le k uk)
      exact ⟨a, fun _ => ⟨ca, aC⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h uk⟩
  choose A hA using ch
  have ca' : ∀ b, b < n → A (c b) b ∈ owners s b := fun b hb => (hA (c b) ⟨b, hb, rfl⟩).1 b hb
  obtain ⟨v, sv, fv, ov⟩ := realize (n := n) s (fun b => A (c b) b) (· < n) ca'
  refine ⟨v, sv.trans_le sM, fv fs, fun k r => ?_⟩
  by_cases uk : used n c k
  · rw [← (hA k uk).2 r]
    unfold share
    congr 1
    apply filter_congr
    intro b hb
    rw [ov b (mem_range.mp hb)]
    constructor <;> rintro ⟨h1, h2⟩ <;> subst h1 <;> exact ⟨rfl, h2⟩
  · have e : ∀ b ∈ range n, ¬ c b = k := fun b hb h => uk ⟨b, mem_range.mp hb, h⟩
    rw [filter_false_of_mem fun b hb h => e b hb h.1, filter_false_of_mem e]
    simp

end Prime

/-- The predicate "(t, q) splittable" for a set `Q` of `q` thieves and every number `t` of types
(Alon 1987, Theorem 1.1): every necklace with a multiple of `q` beads of each type has a fair
division between the thieves of `Q` with at most `t (q - 1)` cuts. The beads are the integers
`i < n`. -/
def Splits (Q : Type) [Fintype Q] [DecidableEq Q] : Prop :=
  ∀ (t n : ℕ) (c : ℕ → Fin t), (∀ k, Fintype.card Q ∣ #{i ∈ range n | c i = k}) →
    ∃ a : ℕ → Q, #{i ∈ range (n - 1) | a i ≠ a (i + 1)} ≤ t * (Fintype.card Q - 1) ∧
      ∀ k j, #{i ∈ range n | c i = k ∧ a i = j} = #{i ∈ range n | c i = k} / Fintype.card Q

/-- The theorem for a prime number of thieves (Alon 1987, Proposition 3.1). -/
theorem splits_prime (p : ℕ) [Fact p.Prime] : Splits (ZMod p) := by
  intro t n c div
  rw [ZMod.card] at div ⊢
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 0, by simp, by simp⟩
  have nb := tucker_bad (p := p) n c hn
  push Not at nb
  obtain ⟨s, Ks, hs⟩ := nb
  have Ws : ∀ k, used n c k → winners n c s k = univ := fun k uk => by
    by_contra h
    exact hs k ⟨uk, h⟩
  obtain ⟨v, sv, nv, fv⟩ := fair_vertex n c div s Ks Ws
  refine ⟨owner v, ?_, fv⟩
  have h1 := owner_cuts v nv
  have h2 : #(univ.filter (used n c)) ≤ t := (card_filter_le _ _).trans (by simp)
  exact (Nat.le_of_lt_succ (h1.trans_le sv)).trans (Nat.mul_le_mul_right (p - 1) h2)

end Lax131068Proofs.NecklacePrime

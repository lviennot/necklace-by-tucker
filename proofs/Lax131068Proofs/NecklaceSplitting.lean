import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Nth
import Lax131068Proofs.NecklacePrime
import Lax131068.NecklaceSplitting

/-!
# Alon's theorem on the splitting of necklaces

A necklace of `n` beads of `t` types, with a multiple of `q` beads of each type, can be cut at
`t (q - 1)` places at most, such that the pieces are distributed between `q` thieves and each thief
receives the same number of beads of each type (N. Alon, *Splitting necklaces*, Advances in
Mathematics 63 (1987)).

If `q = p` is prime, this is `splits_prime`, which uses the Tucker lemma for `ℤ_p`. In general,
the pieces obtained for `q₁` thieves are put together to form `q₁` necklaces, which are split
between `q₂` thieves (`splits_prod`).
-/

namespace Lax131068Proofs.NecklaceSplitting

open Finset Lax131068.Necklace
open Lax131068Proofs.NecklacePrime (Splits splits_prime)

/-- The theorem only depends on the number of thieves. -/
theorem splits_card {Q Q' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    (e : Fintype.card Q = Fintype.card Q') (sQ : Splits Q) : Splits Q' := by
  intro t n c div
  rw [← e] at div ⊢
  obtain ⟨a, ca, fa⟩ := sQ t n c div
  let f := Fintype.equivOfCardEq e
  refine ⟨fun i => f (a i), ?_, fun k j => ?_⟩
  · simpa only [ne_eq, f.injective.eq_iff] using ca
  · rw [← fa k (f.symm j)]
    congr 1
    apply filter_congr
    intro i _
    rw [Equiv.eq_symm_apply]

/-- The elements of `P` before `n`, counted by their rank `Nat.count P i`. -/
theorem rnk_card (P : ℕ → Prop) [DecidablePred P] (Φ : ℕ → Prop) [DecidablePred Φ] (n : ℕ) :
    #{i ∈ range n | P i ∧ Φ (Nat.count P i)} = #{m ∈ range (Nat.count P n) | Φ m} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, filter_insert, Nat.count_succ]
    by_cases hP : P n
    · rw [if_pos hP, range_add_one, filter_insert]
      by_cases hΦ : Φ (Nat.count P n)
      · rw [if_pos ⟨hP, hΦ⟩, if_pos hΦ, card_insert_of_notMem (by simp),
          card_insert_of_notMem (by simp), ih]
      · rw [if_neg (fun h => hΦ h.2), if_neg hΦ, ih]
    · rw [if_neg (fun h => hP h.1), if_neg hP, add_zero, ih]

/-- The beads of a subnecklace, given by the elements of `P`, are counted on the necklace. -/
theorem nth_card (P : ℕ → Prop) [DecidablePred P] (Φ : ℕ → ℕ → Prop) [DecidableRel Φ] (n : ℕ) :
    #{m ∈ range (Nat.count P n) | Φ (Nat.nth P m) m} =
      #{i ∈ range n | P i ∧ Φ i (Nat.count P i)} := by
  rw [← rnk_card P (fun m => Φ (Nat.nth P m) m) n]
  congr 1
  apply filter_congr
  intro i _
  constructor
  · rintro ⟨hP, h⟩
    exact ⟨hP, by rwa [Nat.nth_count hP] at h⟩
  · rintro ⟨hP, h⟩
    exact ⟨hP, by rwa [Nat.nth_count hP]⟩

/-- Consecutive elements of `P` have consecutive ranks. -/
theorem rnk_path (P : ℕ → Prop) [DecidablePred P] (Φ : ℕ → Prop) [DecidablePred Φ] (n : ℕ) :
    #{i ∈ range (n - 1) | P i ∧ P (i + 1) ∧ Φ (Nat.count P i)} ≤
      #{m ∈ range (Nat.count P n - 1) | Φ m} := by
  apply card_le_card_of_injOn (Nat.count P)
  · intro i hi
    simp only [mem_coe, mem_filter, mem_range] at hi ⊢
    obtain ⟨hin, hP, hP1, hΦ⟩ := hi
    have h1 : Nat.count P (i + 1) = Nat.count P i + 1 := by rw [Nat.count_succ, if_pos hP]
    have h2 : Nat.count P (i + 1) < Nat.count P n := Nat.count_strict_mono hP1 (by omega)
    exact ⟨by omega, hΦ⟩
  · intro i hi j hj h
    simp only [mem_coe, mem_filter] at hi hj
    exact Nat.count_injective hi.2.1 hj.2.1 h

/-- The product step (Alon 1987, Proposition 3.2): the pieces given to each thief of `Q1` form a
necklace, which is split between the thieves of `Q2`. -/
theorem splits_prod {Q1 Q2 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Q2] [DecidableEq Q2]
    (h1 : 0 < Fintype.card Q1) (h2 : 0 < Fintype.card Q2) (s1 : Splits Q1) (s2 : Splits Q2) :
    Splits (Q1 × Q2) := by
  intro t n c div
  rw [Fintype.card_prod] at div ⊢
  set q1 := Fintype.card Q1
  set q2 := Fintype.card Q2
  have div1 : ∀ k, q1 ∣ #{i ∈ range n | c i = k} :=
    fun k => dvd_trans (dvd_mul_right _ _) (div k)
  obtain ⟨a1, cuts1, fair1⟩ := s1 t n c div1
  have c'k : ∀ r k, #{m ∈ range (Nat.count (fun i => a1 i = r) n) |
      c (Nat.nth (fun i => a1 i = r) m) = k} = #{i ∈ range n | c i = k} / q1 := by
    intro r k
    rw [nth_card (fun i => a1 i = r) (fun i _ => c i = k), ← fair1 k r]
    congr 1
    apply filter_congr
    intro i _
    exact and_comm
  have b_ex : ∀ r, ∃ b : ℕ → Q2,
      #{m ∈ range (Nat.count (fun i => a1 i = r) n - 1) | b m ≠ b (m + 1)} ≤ t * (q2 - 1) ∧
      ∀ k j, #{m ∈ range (Nat.count (fun i => a1 i = r) n) |
        c (Nat.nth (fun i => a1 i = r) m) = k ∧ b m = j} = #{i ∈ range n | c i = k} / q1 / q2 := by
    intro r
    obtain ⟨b, cb, fb⟩ := s2 t _ (fun m => c (Nat.nth (fun i => a1 i = r) m)) fun k => by
      rw [c'k]
      exact Nat.dvd_div_of_mul_dvd (div k)
    exact ⟨b, cb, fun k j => by rw [fb, c'k]⟩
  choose B hB using b_ex
  let S : Q1 → Finset ℕ := fun r => {i ∈ range (n - 1) | a1 i = r ∧ a1 (i + 1) = r ∧
    B r (Nat.count (fun i => a1 i = r) i) ≠ B r (Nat.count (fun i => a1 i = r) i + 1)}
  set a : ℕ → Q1 × Q2 := fun i => (a1 i, B (a1 i) (Nat.count (fun i' => a1 i' = a1 i) i)) with ha
  refine ⟨a, ?_, ?_⟩
  · calc #{i ∈ range (n - 1) | a i ≠ a (i + 1)}
        ≤ #({i ∈ range (n - 1) | a1 i ≠ a1 (i + 1)} ∪ univ.biUnion S) := by
          apply card_le_card
          intro i hi
          simp only [mem_filter, mem_range] at hi
          rw [mem_union, mem_biUnion]
          by_cases e : a1 i = a1 (i + 1)
          · right
            refine ⟨a1 i, mem_univ _, ?_⟩
            refine mem_filter.mpr ⟨mem_range.mpr hi.1, rfl, e.symm, fun hB => hi.2 ?_⟩
            have hc : Nat.count (fun i' => a1 i' = a1 i) (i + 1) =
                Nat.count (fun i' => a1 i' = a1 i) i + 1 := by
              rw [Nat.count_succ, if_pos rfl]
            simp only [ha]
            rw [← e, hc, hB]
          · left
            simp [hi.1, e]
      _ ≤ #{i ∈ range (n - 1) | a1 i ≠ a1 (i + 1)} + ∑ r, #(S r) :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      _ ≤ t * (q1 - 1) + ∑ _r : Q1, t * (q2 - 1) :=
          Nat.add_le_add cuts1 (sum_le_sum fun r _ =>
            (rnk_path (fun i => a1 i = r) (fun m => B r m ≠ B r (m + 1)) n).trans (hB r).1)
      _ = t * (q1 * q2 - 1) := by
          rw [sum_const, card_univ, smul_eq_mul]
          change t * (q1 - 1) + q1 * (t * (q2 - 1)) = t * (q1 * q2 - 1)
          obtain ⟨x, hx⟩ : ∃ x, q1 = x + 1 := ⟨q1 - 1, by omega⟩
          obtain ⟨y, hy⟩ : ∃ y, q2 = y + 1 := ⟨q2 - 1, by omega⟩
          rw [hx, hy, show (x + 1) * (y + 1) = x * y + x + y + 1 by ring]
          simp only [Nat.add_sub_cancel]
          ring
  · rintro k ⟨r, j⟩
    rw [← Nat.div_div_eq_div_mul, ← (hB r).2 k j,
      nth_card (fun i => a1 i = r) (fun i m => c i = k ∧ B r m = j)]
    congr 1
    apply filter_congr
    intro i _
    simp only [ha, Prod.mk.injEq]
    constructor
    · rintro ⟨hc, rfl, hb⟩
      exact ⟨rfl, hc, hb⟩
    · rintro ⟨rfl, hc, hb⟩
      exact ⟨hc, rfl, hb⟩

/-- The theorem for `q` thieves, by induction on `q`. -/
theorem splits_ord (q : ℕ) (hq : 0 < q) : Splits (Fin q) := by
  induction q using Nat.strong_induction_on with
  | _ q IH =>
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · obtain rfl : q = 1 := by omega
    apply splits_card (Q := Unit) (by simp)
    intro t n c _
    exact ⟨fun _ => (), by simp, by simp⟩
  · have hp := Nat.minFac_prime (show q ≠ 1 by omega)
    have := Fact.mk hp
    have hpos : 0 < q / q.minFac := Nat.div_pos (Nat.minFac_le hq) hp.pos
    apply splits_card (Q := ZMod q.minFac × Fin (q / q.minFac))
    · rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.mul_div_cancel' (Nat.minFac_dvd q),
        Fintype.card_fin]
    · exact splits_prod (by rw [ZMod.card]; exact hp.pos) (by rw [Fintype.card_fin]; exact hpos)
        (splits_prime _) (IH _ (Nat.div_lt_self hq hp.one_lt) hpos)

/-- The beads of `Fin n`, as integers. -/
theorem card_fin_filter (n : ℕ) (Φ : ℕ → Prop) [DecidablePred Φ] :
    #{b : Fin n | Φ b.val} = #{i ∈ range n | Φ i} := by
  apply card_bij (fun b _ => b.val)
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    simp [hb]
  · intro b _ b' _ h
    exact Fin.ext h
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    exact ⟨⟨i, hi.1⟩, by simp [hi.2], rfl⟩

/--
---
conclusion: Lax131068.NecklaceSplitting.necklace_splitting
---
The beads are numbered by integers and the theorem is proved for `q` thieves by induction on
`q`: for a prime number of thieves by the Tucker lemma for `ℤ_p`, and for a product of two numbers
of thieves by splitting again the pieces given to each thief.
-/
theorem necklace_splitting (n t q : ℕ) (hq : 0 < q) (c : Fin n → Fin t)
    (hc : ∀ i, q ∣ beads c i) :
    ∃ a : Fin n → Fin q, cuts a ≤ t * (q - 1) ∧ IsFair c a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun b => b.elim0, by simp [cuts], fun i j => by simp [share, beads]⟩
  let c' : ℕ → Fin t := fun i => if h : i < n then c ⟨i, h⟩ else c ⟨0, hn⟩
  have hc' : ∀ b : Fin n, c' b.val = c b := fun b => by simp [c', b.isLt]
  have hbeads : ∀ k, beads c k = #{i ∈ range n | c' i = k} := by
    intro k
    rw [← card_fin_filter n (fun i => c' i = k)]
    unfold beads
    congr 1
    apply filter_congr
    intro b _
    rw [hc']
  obtain ⟨a, ha, hf⟩ := splits_ord q hq t n c' fun k => by
    rw [Fintype.card_fin, ← hbeads]
    exact hc k
  rw [Fintype.card_fin] at ha hf
  refine ⟨fun b => a b.val, le_trans ?_ ha, fun i j => ?_⟩
  · unfold cuts
    apply card_le_card_of_injOn (fun x => x.1.val)
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
      simp only [mem_coe, mem_filter, mem_range]
      have := x.2.isLt
      refine ⟨by omega, ?_⟩
      rw [hx.1]
      exact hx.2
    · intro x hx y hy h
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx hy
      have h' : x.1.val = y.1.val := h
      exact Prod.ext (Fin.ext h') (Fin.ext (by omega))
  · have : share c (fun b => a b.val) i j = #{x ∈ range n | c' x = i ∧ a x = j} := by
      rw [← card_fin_filter n (fun x => c' x = i ∧ a x = j)]
      unfold share
      congr 1
      apply filter_congr
      intro b _
      rw [hc']
    rw [this, hf, hbeads, Nat.mul_div_cancel' (by rw [← hbeads]; exact hc i)]

#print axioms necklace_splitting

end Lax131068Proofs.NecklaceSplitting

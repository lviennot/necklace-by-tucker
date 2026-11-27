import Lax131068.StarComplex
import Lax131068Proofs.Cochains

/-!
# The cells of K

The coboundary `cobd` of the cochains on the cells, the sum `cubes` over the cells of the
product of the paths of a sequence of elements of `ZMod p`, and the sum `outer` over its
outer boundary, where one factor is the end of its path.
-/

namespace Lax131068Proofs.Cells

open Finset Lax131068.StarComplex Lax131068Proofs.Cochains

variable {p : ℕ}

/-! ## The coboundary -/

/-- The coboundary: the sum over the facets, with the sign `-1` for each edge before the
replaced edge, and the sign `-1` for the replacement of the edge by its inner end. -/
def cobd : (Cell p → ZMod p) → Cell p → ZMod p
  | _, [] => 0
  | φ, .vertex k r :: c => cobd (fun c' => φ (.vertex k r :: c')) c
  | φ, .edge k r :: c =>
    φ (point (k + 1) r ++ c) - φ (point k r ++ c) - cobd (fun c' => φ (.edge k r :: c')) c

theorem point_zero (r : ZMod p) : point 0 r = [] := by simp [point]

theorem point_succ (k : ℕ) (r : ZMod p) : point (k + 1) r = [.vertex (k + 1) r] := by
  simp [point]

theorem mem_point {x : Factor p} {k : ℕ} {r : ZMod p} :
    x ∈ point k r ↔ k ≠ 0 ∧ x = .vertex k r := by
  unfold point; split_ifs with h <;> simp [h]

theorem isFacet_cons {f c : Cell p} (x : Factor p) (h : IsFacet f c) :
    IsFacet (x :: f) (x :: c) := by
  obtain ⟨u, v, k, r, rfl, hf⟩ := h
  refine ⟨x :: u, v, k, r, rfl, ?_⟩
  rcases hf with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The coboundary of `φ` on `c` only depends on the values of `φ` on the facets of `c`. -/
theorem eq_cobd {φ ψ : Cell p → ZMod p} {c : Cell p} (h : ∀ f, IsFacet f c → φ f = ψ f) :
    cobd φ c = cobd ψ c := by
  induction c generalizing φ ψ with
  | nil => rfl
  | cons x c ih =>
    cases x with
    | vertex k r => exact ih fun f hf => h _ (isFacet_cons _ hf)
    | edge k r =>
      simp only [cobd]
      rw [h (point (k + 1) r ++ c) ⟨[], c, k, r, rfl, Or.inr rfl⟩,
        h (point k r ++ c) ⟨[], c, k, r, rfl, Or.inl rfl⟩,
        ih fun f hf => h _ (isFacet_cons _ hf)]

theorem lin_cobd (c : Cell p) : IsLin (fun φ => cobd φ c) := by
  induction c with
  | nil => intro a φ ψ; simp [cobd]
  | cons x c ih =>
    intro a φ ψ
    cases x with
    | vertex k r => exact ih a _ _
    | edge k r =>
      have h := ih a (fun c' => φ (.edge k r :: c')) (fun c' => ψ (.edge k r :: c'))
      simp only at h
      simp only [cobd]; rw [h]; ring

theorem cobd_const (a : ZMod p) (c : Cell p) : cobd (fun _ => a) c = 0 := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    cases x with
    | vertex k r => exact ih
    | edge k r => simp only [cobd]; rw [ih]; ring

theorem cobd_vtx (φ : Cell p → ZMod p) (k : ℕ) (r : ZMod p) (c : Cell p) :
    cobd φ (point k r ++ c) = cobd (fun c' => φ (point k r ++ c')) c := by
  cases k with
  | zero => simp only [point_zero, List.nil_append]
  | succ k => simp only [point_succ, List.singleton_append]; rfl

/-- The coboundary of a coboundary vanishes. -/
theorem cobdK (φ : Cell p → ZMod p) (c : Cell p) : cobd (cobd φ) c = 0 := by
  induction c generalizing φ with
  | nil => rfl
  | cons x c ih =>
    cases x with
    | vertex k r => exact ih (fun c' => φ (.vertex k r :: c'))
    | edge k r =>
      show cobd φ (point (k + 1) r ++ c) - cobd φ (point k r ++ c) -
        cobd (fun c' => φ (point (k + 1) r ++ c') - φ (point k r ++ c') -
          cobd (fun c'' => φ (.edge k r :: c'')) c') c = 0
      rw [(lin_cobd c).sub, ih, (lin_cobd c).sub, cobd_vtx, cobd_vtx]
      ring

/-! ## Cubes and their outer boundaries -/

variable (n : ℕ)

/-- Sum over the cells of the product of the paths of `l`. -/
def cubes : List (ZMod p) → (Cell p → ZMod p) → ZMod p
  | [], φ => φ []
  | r :: l, φ => ∑ k : Fin n, cubes l (fun c => φ (.edge k r :: c))

/-- Sum over the outer boundary of this product, where one factor is the end of its path. -/
def outer : List (ZMod p) → (Cell p → ZMod p) → ZMod p
  | [], _ => 0
  | r :: l, φ =>
    cubes n l (fun c => φ (.vertex n r :: c)) - ∑ k : Fin n, outer l (fun c => φ (.edge k r :: c))

variable {n}

/-- `cubes l φ` only depends on the values of `φ` on the cells of length `l.length` whose
factors belong to the star. -/
theorem eq_cubes {l : List (ZMod p)} {φ ψ : Cell p → ZMod p}
    (h : ∀ c : Cell p, c.length = l.length → (∀ x ∈ c, x.IsIn n) → φ c = ψ c) :
    cubes n l φ = cubes n l ψ := by
  induction l generalizing φ ψ with
  | nil => exact h [] rfl (by simp)
  | cons r l ih =>
    refine Finset.sum_congr rfl fun k _ => ih fun c hc hx => h _ (by simp [hc]) ?_
    intro x hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact k.isLt
    · exact hx x hx'

theorem lin_cubes (l : List (ZMod p)) : IsLin (cubes n l) := by
  induction l with
  | nil => intro a φ ψ; rfl
  | cons r l ih =>
    intro a φ ψ
    simp only [cubes]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => ih a _ _

/-- Stokes formula: the sum of a coboundary over the cubes is the sum over their outer
boundary minus a coboundary in the bar complex. -/
theorem cubes_cobd (hn : 0 < n) (l : List (ZMod p)) (φ : Cell p → ZMod p) :
    cubes n l (cobd φ) = outer n l φ - delta (fun l => cubes n l φ) l := by
  induction l generalizing φ with
  | nil => simp [cubes, outer, cobd, delta]
  | cons r l ih =>
    set g : ℕ → ZMod p := fun k => cubes n l (fun c => φ (point k r ++ c)) with hg
    have e1 : ∀ k : Fin n, cubes n l (fun c => cobd φ (.edge k r :: c)) =
        g (k + 1) - g k - cubes n l (cobd (fun c => φ (.edge k r :: c))) := by
      intro k
      show cubes n l (fun c => φ (point (k + 1) r ++ c) - φ (point k r ++ c) -
        cobd (fun c' => φ (.edge k r :: c')) c) = _
      rw [(lin_cubes l).sub, (lin_cubes l).sub]
    have e2 : ∑ k : Fin n, (g (k + 1) - g k) = g n - g 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n, Finset.sum_range_sub]
    have g0 : g 0 = cubes n l φ := by simp only [hg, point_zero, List.nil_append]
    have gn : g n = cubes n l (fun c => φ (.vertex n r :: c)) := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [hg, point_succ, List.singleton_append]
    show ∑ k : Fin n, cubes n l (fun c => cobd φ (.edge k r :: c)) =
      cubes n l (fun c => φ (.vertex n r :: c)) -
        ∑ k : Fin n, outer n l (fun c => φ (.edge k r :: c)) -
      (cubes n l φ - delta (fun l' => ∑ k : Fin n, cubes n l' (fun c => φ (.edge k r :: c))) l)
    simp only [e1, ih, Finset.sum_sub_distrib]
    rw [(lin_delta l).sum, ← Finset.sum_sub_distrib, e2, g0, gn]
    ring

/-- `outer` commutes with the coboundaries. -/
theorem outer_cobd (hn : 0 < n) (l : List (ZMod p)) (φ : Cell p → ZMod p) :
    outer n l (cobd φ) = delta (fun l => outer n l φ) l := by
  have outerE : ∀ (ψ : Cell p → ZMod p) (l' : List (ZMod p)),
      outer n l' ψ = cubes n l' (cobd ψ) + delta (fun l => cubes n l ψ) l' := by
    intro ψ l'; rw [cubes_cobd hn]; ring
  rw [outerE]
  have e0 : cobd (cobd φ) = fun _ => 0 := funext (cobdK φ)
  have e1 : (fun l' => cubes n l' (cobd φ)) =
      fun l' => outer n l' φ - delta (fun l => cubes n l φ) l' := funext (cubes_cobd hn · φ)
  rw [e0, (lin_cubes l).zero, e1, (lin_delta l).sub, deltaK]
  ring

/-! ## The cells of K -/

theorem inK_mono {N N' : ℕ} {c : Cell p} (h : InK n N c) (hN : N ≤ N') : InK n N' c :=
  ⟨h.1, h.2.1, h.2.2.trans hN⟩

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

/-- A facet of a cell of K is a cell of K. -/
theorem inK_facet {N : ℕ} {c f : Cell p} (hc : InK n N c) (hf : IsFacet f c) : InK n N f := by
  obtain ⟨u, v, k, r, rfl, hf⟩ := hf
  have hk : k < n := hc.1 (.edge k r) (by simp)
  rcases hf with rfl | rfl
  · exact inK_point hk.le hc
  · exact inK_point hk hc

/-- `outer l φ` only depends on the values of `φ` on the cells of K with at most
`l.length` factors. -/
theorem eq_outer (hn : 0 < n) {l : List (ZMod p)} {φ ψ : Cell p → ZMod p}
    (h : ∀ c : Cell p, InK n l.length c → φ c = ψ c) : outer n l φ = outer n l ψ := by
  induction l generalizing φ ψ with
  | nil => rfl
  | cons r l ih =>
    simp only [outer]
    congr 1
    · refine eq_cubes fun c hc hx => h _ ⟨?_, ⟨r, by simp⟩, by simp [hc]⟩
      intro x hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact ⟨Nat.one_le_iff_ne_zero.mpr (by omega), le_rfl⟩
      · exact hx x hx'
    · refine Finset.sum_congr rfl fun k _ => ih fun c hc => h _ ⟨?_, ?_, ?_⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact k.isLt
        · exact hc.1 x hx'
      · obtain ⟨r', hr'⟩ := hc.2.1; exact ⟨r', List.mem_cons_of_mem _ hr'⟩
      · simpa using hc.2.2

theorem lin_outer (l : List (ZMod p)) : IsLin (outer n l) := by
  induction l with
  | nil => intro a φ ψ; simp [outer]
  | cons r l ih =>
    intro a φ ψ
    simp only [outer]
    rw [(lin_cubes l) a _ _]
    have e : ∀ k : Fin n, outer n l (fun c => a * φ (.edge k r :: c) + ψ (.edge k r :: c)) =
        a * outer n l (fun c => φ (.edge k r :: c)) + outer n l (fun c => ψ (.edge k r :: c)) :=
      fun k => ih a _ _
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-! ## The action of `ZMod p` on cells -/

theorem shift_point (a : ZMod p) (k : ℕ) (r : ZMod p) (c : Cell p) :
    shift a (point k r ++ c) = point k (r + a) ++ shift a c := by
  unfold point; split_ifs <;> rfl

theorem cubes_sh (k : ZMod p) (l : List (ZMod p)) (φ : Cell p → ZMod p) :
    cubes n (sh k l) φ = cubes n l (fun c => φ (shift k c)) := by
  induction l generalizing φ with
  | nil => rfl
  | cons r l ih =>
    rw [sh_cons]
    exact Finset.sum_congr rfl fun j _ => ih _

theorem outer_sh (k : ZMod p) (l : List (ZMod p)) (φ : Cell p → ZMod p) :
    outer n (sh k l) φ = outer n l (fun c => φ (shift k c)) := by
  induction l generalizing φ with
  | nil => rfl
  | cons r l ih =>
    rw [sh_cons]
    simp only [outer]
    congr 1
    · exact cubes_sh k l _
    · exact Finset.sum_congr rfl fun j _ => ih _

/-- The coboundary commutes with the action. -/
theorem cobd_sh (k : ZMod p) (c : Cell p) (φ : Cell p → ZMod p) :
    cobd φ (shift k c) = cobd (fun c => φ (shift k c)) c := by
  induction c generalizing φ with
  | nil => rfl
  | cons x c ih =>
    cases x with
    | vertex j r => exact ih _
    | edge j r =>
      show φ (point (j + 1) (r + k) ++ shift k c) - φ (point j (r + k) ++ shift k c) -
          cobd (fun c' => φ (.edge j (r + k) :: c')) (shift k c) =
        φ (shift k (point (j + 1) r ++ c)) - φ (shift k (point j r ++ c)) -
          cobd (fun c' => φ (shift k (.edge j r :: c'))) c
      rw [shift_point, shift_point, ih]
      rfl

end Lax131068Proofs.Cells

import Lax131068.ZpTucker
import Lax131068Proofs.Cells

/-!
# A Tucker lemma for `ZMod p`

A labelling `(m, ρ)` gives a map `pull` from the cochains on sequences of elements of
`ZMod p` to the cochains of K, by a sum over the flags of faces, and the paths of the star
give a map back, `outer`. The composition commutes with the coboundary and with the action.
The cochain `1` of dimension `0` is the norm of some cochain `w₀`, the coboundary of `w₀` is
of the form `w₁ (s + 1) - w₁ s` for some `w₁`, the coboundary of `w₁` is the norm of some
`w₂`, etc. The values on the hemispheres `hemi` are equal to `1` from dimension `0` to
dimension `M`, but in dimension `M`, two consecutive first components of the labels on a
flag are equal, hence the value is `0`.
-/

namespace Lax131068Proofs.ZpTucker

open Finset Lax131068.StarComplex Lax131068Proofs.Cochains Lax131068Proofs.Cells

section Tucker

variable {p : ℕ}

/-! ## Pulling back cochains along a labelling -/

section Pull

variable (m : Cell p → ZMod p)

/-- Sum over the flags of faces of `c`, from `c` to dimension 0, of `u` on their labels. -/
def pull : ℕ → (List (ZMod p) → ZMod p) → Cell p → ZMod p
  | 0, u, c => u [m c]
  | d + 1, u, c => cobd (pull d (fun l => u (m c :: l))) c

variable {m}

theorem eq_pull {d : ℕ} {u v : List (ZMod p) → ZMod p} (c : Cell p)
    (h : ∀ l : List (ZMod p), l.length = d + 1 → u l = v l) : pull m d u c = pull m d v c := by
  induction d generalizing u v c with
  | zero => exact h _ rfl
  | succ d ih => exact eq_cobd fun f _ => ih f fun l hl => h _ (by simp [hl])

theorem lin_pull (d : ℕ) (c : Cell p) : IsLin (fun u => pull m d u c) := by
  induction d generalizing c with
  | zero => intro a u v; rfl
  | succ d ih =>
    intro a u v
    show cobd (pull m d (fun l => a * u (m c :: l) + v (m c :: l))) c =
      a * cobd (pull m d (fun l => u (m c :: l))) c + cobd (pull m d (fun l => v (m c :: l))) c
    rw [← (lin_cobd c) a]
    exact eq_cobd fun f _ => ih f a _ _

/-- `pull` commutes with the coboundaries. -/
theorem pull_delta (d : ℕ) (u : List (ZMod p) → ZMod p) (c : Cell p) :
    pull m (d + 1) (delta u) c = cobd (pull m d u) c := by
  induction d generalizing u c with
  | zero =>
    show cobd (fun f => u [m f] - (u [m c] - 0)) c = cobd (fun f => u [m f]) c
    rw [(lin_cobd c).sub, cobd_const, sub_zero]
  | succ d ih =>
    have e : pull m (d + 1) (fun l => delta u (m c :: l)) =
        fun f => pull m (d + 1) u f - cobd (pull m d (fun l => u (m c :: l))) f := by
      funext f
      rw [← ih]
      exact (lin_pull (d + 1) f).sub u _
    show cobd (pull m (d + 1) (fun l => delta u (m c :: l))) c = _
    rw [e, (lin_cobd c).sub, cobdK, sub_zero]

variable {n M : ℕ}

/-- `pull` commutes with the action, by the equivariance of `m`. -/
theorem pull_sh (hm : ∀ c, InK n (M + 1) c → ∀ a, m (shift a c) = m c + a)
    (d : ℕ) (u : List (ZMod p) → ZMod p) (k : ZMod p) (c : Cell p) (hc : InK n (M + 1) c) :
    pull m d u (shift k c) = pull m d (fun l => u (sh k l)) c := by
  induction d generalizing u c with
  | zero => show u [m (shift k c)] = u (sh k [m c]); rw [hm c hc]; rfl
  | succ d ih =>
    show cobd (pull m d (fun l => u (m (shift k c) :: l))) (shift k c) =
      cobd (pull m d (fun l => u (sh k (m c :: l)))) c
    rw [cobd_sh]
    refine eq_cobd fun f hf => ?_
    rw [ih _ f (inK_facet hc hf), hm c hc]
    rfl

/-- A normalized cochain of dimension `d` pulls back to `0` on the cells of rank less than
`d`: along each flag, the first component of the label is constant on two consecutive faces,
or the rank decreases. -/
theorem pull_eq0 {ρ : Cell p → ℕ}
    (hfac : ∀ c f, InK n (M + 1) c → IsFacet f c → m f = m c ∨ ρ f < ρ c)
    (d : ℕ) (u : List (ZMod p) → ZMod p) (c : Cell p) (hc : InK n (M + 1) c) (hu : Nml d u)
    (hρ : ρ c < d) : pull m d u c = 0 := by
  induction d generalizing u c with
  | zero => omega
  | succ d ih =>
    show cobd (pull m d (fun l => u (m c :: l))) c = 0
    refine (eq_cobd (ψ := fun _ => 0) fun f hf => ?_).trans (cobd_const 0 c)
    rcases hfac c f hc hf with hmf | hrf
    · cases d with
      | zero => show u [m c, m f] = 0; rw [hmf]; exact hu [] (m c) [] rfl
      | succ d =>
        show cobd (pull m d (fun l => u (m c :: m f :: l))) f = 0
        refine (eq_cobd (ψ := fun _ => 0) fun g _ => ?_).trans (cobd_const 0 f)
        refine (eq_pull (v := fun _ => 0) g fun l hl => ?_).trans (lin_pull d g).zero
        rw [hmf]; exact hu [] (m c) l (by simp [hl])
    · exact ih _ f (inK_facet hc hf) (nml_cons _ hu) (by omega)

end Pull

/-! ## Hemispheres -/

variable [NeZero p]

/-- Sum over the hemisphere of dimension `d` (Meunier (2014), Section 3.3), by induction. -/
def hemi : ℕ → (List (ZMod p) → ZMod p) → ZMod p
  | 0, u => u [0]
  | d + 1, u => hemi d (act d (fun l => u (0 :: l)))

theorem eq_hemi {d : ℕ} {u v : List (ZMod p) → ZMod p}
    (h : ∀ l : List (ZMod p), l.length = d + 1 → u l = v l) : hemi d u = hemi d v := by
  induction d generalizing u v with
  | zero => exact h _ rfl
  | succ d ih => exact ih fun l hl => eq_act fun l' hl' => h _ (by simp [hl', hl])

theorem lin_hemi (d : ℕ) : IsLin (hemi (p := p) d) := by
  induction d with
  | zero => intro a u v; rfl
  | succ d ih =>
    intro a u v
    show hemi d (act d (fun l => a * u (0 :: l) + v (0 :: l))) =
      a * hemi d (act d (fun l => u (0 :: l))) + hemi d (act d (fun l => v (0 :: l)))
    rw [← ih a]
    congr 1; funext l; exact (lin_act d l) a _ _

/-- The boundary of the hemisphere of dimension `d + 1` is the image of the hemisphere of
dimension `d` by `act d`. -/
theorem hemi_delta (d : ℕ) (u : List (ZMod p) → ZMod p) :
    hemi (d + 1) (delta u) = hemi d (act d u) := by
  induction d generalizing u with
  | zero =>
    show act 0 (fun l => delta u (0 :: l)) [0] = act 0 u [0]
    simp only [act_even (Nat.zero_mod 2)]
    show ∑ k : ZMod p, (u (sh k [0]) - (u [0] - 0)) = ∑ k : ZMod p, u (sh k [0])
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      ZMod.natCast_self]
    ring
  | succ d ih =>
    have e : act (d + 1) (fun l => delta u (0 :: l)) =
        fun l => act (d + 1) u l - delta (act (d + 1) (fun l => u (0 :: l))) l := by
      funext l
      rw [← act_delta]
      exact (lin_act (d + 1) l).sub u _
    show hemi (d + 1) (act (d + 1) (fun l => delta u (0 :: l))) = hemi (d + 1) (act (d + 1) u)
    rw [e, (lin_hemi (d + 1)).sub, ih]
    have e2 : act d (act (d + 1) (fun l => u (0 :: l))) = fun _ => 0 := funext (actK d _)
    rw [e2, (lin_hemi d).zero, sub_zero]

/-! ## Evaluation on the hemispheres -/

variable (n : ℕ) (m : Cell p → ZMod p)

/-- The value of the pulled back cochain `u` on the image by `outer` of the hemisphere. -/
def ev (d : ℕ) (u : List (ZMod p) → ZMod p) : ZMod p :=
  hemi d (fun l => outer n l (pull m d u))

variable {n m} {M : ℕ}

/-- `outer` and `pull` commute with `act d`. -/
theorem act_outer (hn : 0 < n) (hm : ∀ c, InK n (M + 1) c → ∀ a, m (shift a c) = m c + a)
    (d : ℕ) (u : List (ZMod p) → ZMod p) (l : List (ZMod p)) (hl : l.length ≤ M + 1) :
    act d (fun l => outer n l (pull m d u)) l = outer n l (pull m d (act d u)) := by
  have e : ∀ k, outer n (sh k l) (pull m d u) = outer n l (pull m d (fun s => u (sh k s))) := by
    intro k
    rw [outer_sh]
    exact eq_outer hn fun c hc => pull_sh hm d u k c (inK_mono hc hl)
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · simp only [act_even hd]
    simp only [e]
    rw [← (lin_outer l).sum]
    congr 1; funext c
    exact ((lin_pull d c).sum univ _).symm
  · simp only [act_odd hd]
    rw [e 1, ← (lin_outer l).sub]
    congr 1; funext c
    exact ((lin_pull d c).sub _ _).symm

/-- The value of a coboundary on the hemisphere of dimension `d + 1`. -/
theorem ev_delta (hn : 0 < n) (hm : ∀ c, InK n (M + 1) c → ∀ a, m (shift a c) = m c + a)
    (d : ℕ) (u : List (ZMod p) → ZMod p) (hd : d ≤ M) :
    ev n m (d + 1) (delta u) = ev n m d (act d u) := by
  have e : (fun l => outer n l (pull m (d + 1) (delta u))) =
      delta (fun l => outer n l (pull m d u)) := by
    funext l
    rw [← outer_cobd hn]
    congr 1; funext c; exact pull_delta d u c
  unfold ev
  rw [e, hemi_delta]
  exact eq_hemi fun l hl => act_outer hn hm d u l (by omega)

theorem eq_ev {d : ℕ} {u v : List (ZMod p) → ZMod p}
    (h : ∀ s : List (ZMod p), s.length = d + 1 → u s = v s) : ev n m d u = ev n m d v := by
  unfold ev
  congr 1; funext l; congr 1; funext c; exact eq_pull c h

end Tucker

/-! ## The Tucker lemma -/

/--
---
conclusion: Lax131068.ZpTucker.zp_tucker
---
If no facet changes the first component of the label without decreasing the second one, then
the value on the hemisphere of dimension `M` of the pullback of a chain of primitives of the
cochain `1` is both `1`, by induction on the dimension, and `0`, since two consecutive first
components of the labels on each flag are equal.
-/
theorem zp_tucker (p n M : ℕ) (hp : 2 ≤ p) (hn : 0 < n)
    (m : Cell p → ZMod p) (ρ : Cell p → ℕ)
    (hm : ∀ c, InK n (M + 1) c → ∀ a, m (shift a c) = m c + a)
    (hρ : ∀ c, InK n (M + 1) c → ρ c < M) :
    ∃ c f, InK n (M + 1) c ∧ IsFacet f c ∧ m f ≠ m c ∧ ρ c ≤ ρ f := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  by_contra hne
  have hfac : ∀ c f, InK n (M + 1) c → IsFacet f c → m f = m c ∨ ρ f < ρ c := by
    intro c f hc hf
    by_contra h
    push Not at h
    exact hne ⟨c, f, hc, hf, h.1, h.2⟩
  have chain : ∀ d, d ≤ M → ∃ w : List (ZMod p) → ZMod p, Nml d w ∧
      ev n m d (act d w) = 1 ∧ ∀ s : List (ZMod p), s.length = d + 2 → delta (act d w) s = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      have e : ∀ s : List (ZMod p), s ≠ [] → act 0 (prim 0 (fun _ => 1)) s = 1 := fun s hs =>
        primK 0 _ s hs fun k => by simp [act]
      refine ⟨prim 0 (fun _ => 1), nml_prim (fun a x b hab => by omega), ?_, ?_⟩
      · rw [eq_ev (v := fun _ => 1) fun s hs => e s (by rintro rfl; simp at hs)]
        simp [ev, hemi, outer, cubes, pull]
      · intro s hs
        rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, s⟩⟩⟩
        · simp at hs
        · simp at hs
        · show act 0 _ [y] - (act 0 _ [x] - 0) = 0
          rw [e _ (by simp), e _ (by simp)]; ring
        · simp at hs
    | succ d ih =>
      intro hd
      obtain ⟨w, nw, ew, dw⟩ := ih (by omega)
      have e : ∀ s : List (ZMod p), s.length = d + 2 →
          act (d + 1) (prim (d + 1) (delta w)) s = delta w s := by
        intro s hs
        refine primK (d + 1) _ s (by rintro rfl; simp at hs) fun k => ?_
        rw [act_add_two, act_delta, dw _ (by simp [hs])]
      refine ⟨prim (d + 1) (delta w), nml_prim (nml_delta nw), ?_, ?_⟩
      · rw [eq_ev e, ev_delta hn hm d w (by omega)]; exact ew
      · intro s hs
        rw [eq_delta (v := delta w) fun l hl => e l (by omega), deltaK]
  obtain ⟨w, nw, ew, -⟩ := chain M le_rfl
  have h0 : ev n m M (act M w) = 0 := by
    unfold ev
    refine (eq_hemi (v := fun _ => 0) fun l hl => ?_).trans (lin_hemi M).zero
    refine (eq_outer hn (ψ := fun _ => 0) fun c hc => ?_).trans (lin_outer l).zero
    have hK : InK n (M + 1) c := inK_mono hc (by omega)
    exact pull_eq0 hfac M _ c hK (nml_act nw) (hρ c hK)
  rw [ew] at h0
  exact one_ne_zero h0

#print axioms zp_tucker

end Lax131068Proofs.ZpTucker

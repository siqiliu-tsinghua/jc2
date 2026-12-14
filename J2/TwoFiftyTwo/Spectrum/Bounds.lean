module

public import J2.TwoFiftyTwo.Spectrum.Line
public import J2.Residue.Unpad

/-! # The two supporting lines of the small output -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum
open MvPolynomial TwoRoots Residue

variable {K : Type*} [Field K] {P Q H U V : Plane K} {r m : ℕ}
    {z β c d J : K}
    {a e : K} {L : Type*} [Field L] {u v : L}

def panel (m : ℕ) (d : K) (U : Plane K) :=
  ThreeFives.pole m (middle m d U)

theorem Side.turned (h : Side P r β c d) :
    Bound (dir 7 12) (tilt d (Moment.turn (r*3) (2*(r*3)) (moved (r*3) β c P)))
      (43*r) := by
  apply Bound.tilt _ (by decide)
  intro l hl
  obtain ⟨v,hv,rfl⟩ := Moment.turn_hit hl
  have hp := h.box.left _ hv
  have hq := h.box.right _ hv
  have ht := h.low _ hv
  rw [wt_inward] at ht
  rw [wt_axis] at hp hq
  rw [wt_dir,idx_left,idx_right]
  omega

theorem Side.polygon (h : Side P r β c d) {l : Exponent}
    (hl : l ∈ (panel (r*3) d (moved (r*3) β c P)).support) :
    l 0 ≤ r*3 ∧ 2*l 0+7*l 1 ≤ 7*r := by
  obtain ⟨v,hv,rfl⟩ := reindex_hit hl
  have hw := middle_height _ _ _ _ hv
  rw [wt_axis] at hw
  obtain ⟨w,hu,rfl⟩ := reindex_hit hv
  have ht := h.turned _ hu
  have hr := h.reverse _ hu
  rw [wt_inward] at hr
  rw [wt_dir] at ht
  simp only [wt_mixed,wt_inward,idx_left,idx_right] at hw ⊢
  omega

theorem Side.upper (h : Side P r β c d) :
    Bound (dir 2 7) (panel (r*3) d (moved (r*3) β c P)) (7*r) := by
  intro l hl
  have := h.polygon hl
  rw [wt_dir]
  omega

theorem Side.lower (h : Side P r β c d) {n : ℕ} (hn : 23*r < 7*(n+1)) :
    Bound (dir 1 2) (panel (r*3) d (moved (r*3) β c P)) n := by
  intro l hl
  have := h.polygon hl
  rw [wt_dir]
  omega

theorem light (a c : K) :
    Bound (dir 2 1) (C a+C c*x K) 2 :=
  ((bound_C _ a).mono (by decide)).add ((bound_x _ _).C_mul _)

theorem line_upper (a c e : K) : Bound (dir 2 1) (line a c e) 7 :=
  ((((light a c).mono (by decide)).add
    ((((bound_x _ _).pow 2).C_mul _).mono (by decide)))).add
    (((bound_x _ _).pow 3).mul (bound_y _ _))

theorem line_lower (a c e : K) : Bound (dir 1 (-1)) (line a c e) 2 :=
  (((((bound_C _ a).mono (by decide)).add ((bound_x _ _).C_mul c)).mono (by decide)).add
    (((bound_x _ _).pow 2).C_mul e)).add (((bound_x _ _).pow 3).mul (bound_y _ _))

theorem unpad_bound {i j b : ℤ} {m : ℕ} (hp : Bound (dir i j) (x K^m*P) b) :
    Bound (dir i j) P (b-m*i) := by
  intro l hl
  have hv := entry_pad P (l 0) (l 1) m
  rw [entry,entry,idx_eta] at hv
  have he := hp _ (mem_support_iff.mpr (hv.trans_ne (mem_support_iff.mp hl)))
  rw [wt_dir,idx_left,idx_right,Nat.cast_add,add_mul] at he
  rw [wt_dir]; omega

theorem Side.support (h : Side P r β c d)
    (he : pad (r*3) a c d e (moved (r*3) β c P) = x K^(r*3)*U) :
    Bound (dir 2 1) U r ∧ Bound (dir 1 (-1)) U (↑(23*r/7:ℕ)-↑(r*3:ℕ)) := by
  have hh := h.upper.subst (bound_x K (dir 2 1)) (line_upper a c e)
  have hl := (h.lower (n := 23*r/7) (by omega)).subst (bound_x K (dir 1 (-1))) (line_lower a c e)
  change subst (x K) (line a c e) (panel (r*3) d (moved (r*3) β c P)) = _ at he
  rw [he] at hh hl
  exact ⟨(unpad_bound hh).mono (by omega),(unpad_bound hl).mono (by omega)⟩

end J2.TwoFiftyTwo.Spectrum

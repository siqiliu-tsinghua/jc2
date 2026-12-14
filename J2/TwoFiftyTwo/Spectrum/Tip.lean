module

public import J2.TwoFiftyTwo.Spectrum.Bounds
public import J2.Local.Unpad

/-! # The w⁵ coefficient before the final substitution -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum
open MvPolynomial TwoRoots Residue

variable {K : Type*} [Field K] {P Q H U V : Plane K} {r m : ℕ}
    {z β c d J : K}
    {a e : K} {L : Type*} [Field L] {u v : L}
    {i j k n : ℕ}

theorem x_head (K : Type*) [Field K] (w : Weight) :
    face w (w 0) (x K) = x K :=
  (isWeightedHomogeneous_X K w 0).weightedHomogeneousComponent_same

theorem last_tilt (h : Bound (axis 1) P m) (i : ℕ) (d : K) :
    entry (tilt d P) i m = entry P i m := by
  have he : face (axis 1) 1 (shiftY 1 d) = y K := by
    rw [shiftY,map_add,pow_one,((bound_x K (axis 1)).C_mul d).face_zero (by decide : axis 1 0 < 1),
      add_zero]
    exact (isWeightedHomogeneous_X K (axis 1) 1).weightedHomogeneousComponent_same
  have hi : wt (axis 1) (idx i m) = m := by simp
  rw [← entry_face hi,tilt,h.face_subst (bound_x _ _) (bound_shiftY (by decide : 1 * axis 1 0 ≤ axis 1 1) d),
    x_head,show axis 1 1 = 1 by rfl,he,subst_id,entry_face hi]

theorem last_pole (h : Bound (axis 1) P m) (i : ℕ) :
    entry (ThreeFives.pole m P) 0 i = entry P i m := by
  unfold entry
  conv_lhs => rw [ThreeFives.pole,P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hw := h _ hl
  rw [wt_axis] at hw
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_mixed]
  have he : idx ((m:ℤ)-(1*(l 1:ℤ)-0*(l 0:ℤ))).toNat (l 0) = idx 0 i ↔ l = idx i m := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨hv,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    · rintro rfl; simp
  simp only [he]

theorem last_middle (h : Side P r β c d) (i : ℕ) :
    entry (middle (r*3) d (moved (r*3) β c P)) i (r*3) =
      entry (tilt d (Moment.turn (r*3) (2*(r*3)) (moved (r*3) β c P))) i (r*3) := by
  let W := tilt d (Moment.turn (r*3) (2*(r*3)) (moved (r*3) β c P))
  change entry (reindex (inward 2 1) (-(2:ℤ)*↑(r*3:ℕ)) 1 W) i (r*3) = entry W i (r*3)
  unfold entry
  conv_lhs => rw [W.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [W.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hw := h.reverse _ hl
  rw [wt_inward] at hw
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_inward]
  congr 1
  apply propext
  rw [idx_eq_iff]
  constructor
  · rintro ⟨hv,ht⟩
    exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
  · rintro rfl
    refine ⟨?_,idx_right _ _⟩
    rw [idx_left,idx_right]
    omega

theorem Side.tip (h : Side P 5 β c d) (hs : Starts (moved 15 β c P) 25) :
    entry (panel 15 d (moved 15 β c P)) 0 5 ≠ 0 := by
  have hh : Bound (axis 1) (Moment.turn 15 (2*15) (moved 15 β c P)) 15 :=
    (Moment.turn_bound _ _ _).right
  erw [panel,last_pole (middle_height _ _ _),last_middle h,last_tilt hh,
    h.box.read (i := 0) (j := 25) rfl rfl]
  exact mem_support_iff.mp hs.mem

theorem line_top (a c e : K) : face (dir 2 1) 7 (line a c e) = x K^3*y K := by
  have hl : Bound (dir 2 1) (C a+C c*x K+C e*x K^2) 4 :=
    ((light a c).mono (by decide)).add (((bound_x _ _).pow 2).C_mul e)
  rw [line,map_add,hl.face_zero (by decide : (4:ℤ) < 7),zero_add]
  have hv := face_monomial (dir 2 1) 7 (idx 3 1) (1:K)
  simpa [wt_dir,monomial_pair] using hv

theorem raise_entry (P : Plane K) (i j : ℕ) :
    entry (subst (x K) (x K^3*y K) P) (i+3*j) j = entry P i j := by
  unfold entry
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [coeff_monomial,monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    mul_pow,← pow_mul,← mul_assoc (x K^l 0),← pow_add]
  change entry _ _ _ = _
  rw [entry_monomial]
  have he : l 0+3*l 1 = i+3*j ∧ l 1 = j ↔ l = idx i j := by
    constructor
    · rintro ⟨hv,ht⟩
      exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
    · rintro rfl; simp
  simp only [he]

theorem Side.leading (h : Side P 5 β c d) (hs : Starts (moved 15 β c P) 25)
    (he : pad 15 a c d e (moved 15 β c P) = x K^15*U) : entry U 0 5 ≠ 0 := by
  have hv := h.upper.face_subst (bound_x K (dir 2 1)) (line_upper a c e)
  change subst (x K) (line a c e) (panel (5*3) d (moved (5*3) β c P)) = x K^15*U at he
  erw [he,x_head K (dir 2 1),line_top] at hv
  have hr := congrArg (fun W => entry W (0+3*5) 5) hv
  erw [entry_face (by rw [wt_dir,idx_left,idx_right]; decide),entry_pad U 0 5 15,raise_entry,
    entry_face (by rw [wt_dir,idx_left,idx_right]; decide)] at hr
  exact hr.trans_ne (h.tip hs)

end J2.TwoFiftyTwo.Spectrum

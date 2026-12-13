module

public import J2.Approx.Free
public import J2.Local.Rim
public import J2.Moment.Turn

/-! # The reverse weighted order supplied by two width bounds -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Moment

variable {K : Type*} [Field K] {P : Plane K} {m l N : ℕ} {d : K}

theorem Moment.Box.diagonal (hp : Box P m (2*m)) (hm : m ≤ N) (hl : N+l = 2*m) :
    faceCol (dir 1 1) N (Moment.turn m (2*m) P) = diagonalRow m l P := by
  ext j
  rw [diagonal_coeff]
  split
  next hj =>
    have he : wt (dir 1 1) (idx (N-j) j) = N := by rw [wt_dir,idx_left,idx_right]; omega
    have hh := profile_coeff (homogeneous_face _ _ (Moment.turn m (2*m) P))
      (by decide : (1:Fin 2) ≠ 0) (by decide : dir 1 1 0 ≠ 0) he
    rw [idx_right,coeff_face,ite_eq_left he] at hh
    exact hh.trans (hp.read (Nat.sub_add_cancel hj) (by omega))
  next hj =>
    by_contra hn
    obtain ⟨v,hv,he⟩ := profile_hit (i := 1) hn
    have hh := (turn_bound _ _ _).right _ (mem_face_iff.mp hv).1
    rw [wt_axis] at hh
    omega

theorem Rim.reverse (h : Rim m P d) (hp : Level (dir 1 1) P (2*m)) :
    Bound (inward 2 1) (tilt d (Moment.turn m (2*m) P)) (-((2:ℤ)*m)) := by
  simp only [Level,dir_one,mul_one] at hp
  have hb : Box P m (2*m) := by
    refine ⟨h.width,fun v hv => ?_⟩
    have := hp v hv
    rw [wt_dir] at this
    rw [wt_axis]; omega
  have hh : Bound (inward 1 1) (Moment.turn m (2*m) P) (-(m:ℤ)) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := Moment.turn_hit (m := m) (M := 2*m) (P := P) ht
    have := hp v hv
    rw [wt_dir] at this
    rw [wt_inward,idx_left,idx_right]
    omega
  intro t ht
  have hu := hh.tilt (by decide) d t ht
  rw [wt_inward] at hu ⊢
  by_contra! he
  have hw : wt (dir 1 1) t = ↑(t 0+t 1:ℕ) := by simp [wt_dir]
  have hz : (faceCol (dir 1 1) (↑(t 0+t 1:ℕ)) (tilt d (Moment.turn m (2*m) P))).coeff (t 1) ≠ 0 :=
    profile_mem (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
      (by decide : dir 1 1 0 ≠ 0) (mem_face_iff.mpr ⟨ht,hw⟩)
  rw [faceCol_tilt,hb.diagonal (by omega) (by omega : t 0+t 1+(2*m-(t 0+t 1)) = 2*m)] at hz
  exact hz (Polynomial.X_pow_dvd_iff.mp (h.translated _) _ (by omega))

end J2

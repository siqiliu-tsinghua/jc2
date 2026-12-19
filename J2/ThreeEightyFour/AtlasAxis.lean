module

public import J2.ThreeEightyFour.AtlasCorners

/-! # The original degree sixteen and the cubic part of the shift -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Single21
open MvPolynomial Residue

variable {K : Type*} [Field K] {P W : Plane K} {h e n : ℕ} {a t u v b w : K}

theorem cubic_deg (u v b w : K) (h : ℕ) :
    Bound (dir h (A h)) (cubic u v b w) (↑(3*h:ℕ)) := by
  intro d hd
  obtain ⟨hx,hy⟩ := (offset u v b w).exponents hd
  rw [wt_dir,hy,Nat.cast_zero,zero_mul,add_zero,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hx) (by simp)

theorem nonzero (g : End h 2 P) (hm : Mode h) (hp : Bound ordinary P 64)
    (hs : Starts P 48)
    (hb : Bound (inward 4 1) (slide (cubic u v b w) (turn 64 P)) (-64)) :
    entry (out 64 (cubic u v b w) P) 0 16 ≠ 0 := by
  have hh : Bound (dir h (A h)) (turn 64 P) (↑(A h*16:ℕ)) := g.top hm hp
  have hv := turn_mem_of hp (l := 16) (by decide) hs.mem
  have hi : wt (dir h (A h)) (idx 0 16) = (↑(A h*16:ℕ)) := by simp [wt_dir,mul_comm]
  have hy : Bound (dir h (A h)) (y K+cubic u v b w) (dir h (A h) 1) :=
    (offset u v b w).bound (by simp) (by simp [A]; omega)
  have hf : face (dir h (A h)) (↑(A h*16:ℕ)) (slide (cubic u v b w) (turn 64 P)) =
      face (dir h (A h)) (↑(A h*16:ℕ)) (turn 64 P) := by
    rw [slide,hh.face_subst (bound_x _ _) hy,map_add,
      (cubic_deg u v b w h).face_zero (by simp [A]; omega),add_zero,
      (isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same,
      (isWeightedHomogeneous_X K _ 1).weightedHomogeneousComponent_same,subst_id]
  unfold inward at hb
  change entry (reindex (dir (-1) (-4)) (-64) 1 (slide (cubic u v b w) (turn 64 P))) 0 16 ≠ 0
  rw [hb.dir_entry (i := 0) (by decide) (by decide),← entry_face hi,hf,entry_face hi]
  exact mem_support_iff.mp hv

theorem triple_face (u v b w : K) :
    face (dir 1 3) 3 (cubic u v b w) = C w*x K^3 := by
  have hl : Bound (dir 1 3) (C u+C v*x K+C b*x K^2) 2 := by
    have ho : Offset (C u+C v*x K+C b*x K^2) 2 := by
      simpa using (((Offset.zero 2).add_term (l := 0) (by decide) u).add_term
        (l := 1) (by decide) v).add_term (l := 2) (by decide) b
    intro d hd
    obtain ⟨hx,hy⟩ := ho.exponents hd
    rw [wt_dir,hy]
    omega
  rw [cubic,map_add,hl.face_zero (by decide),zero_add,face_C_mul]
  apply congrArg (C w * ·)
  exact ((bound_x K (dir 1 3)).face_pow 3).trans (by
    rw [(isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same])

theorem low_row (hp : Bound ordinary P (↑(32*e:ℕ)))
    (hf : Bound (dir 1 4) P (↑(33*e:ℕ))) (he : 2 ≤ e) (hn : n+4 = 33*e) :
    entry (slide (cubic u v b w) P) (n+3) 0 =
      w*entry (slide (cubic u v b w) P) n 1 := by
  have ht : Bound (dir 1 3) P (↑(n+3:ℕ)) := by
    intro d hd
    have hj := hp d hd
    have hk := hf d hd
    rw [wt_ordinary,degree_pair] at hj
    rw [wt_dir] at hk ⊢
    omega
  obtain ⟨k,hk⟩ : ∃ k : K, face (dir 1 3) (↑(n+3:ℕ)) P = C k*(x K^n*y K) := by
    by_cases hz : face (dir 1 3) (↑(n+3:ℕ)) P = 0
    · exact ⟨0,by rw [hz,map_zero,zero_mul]⟩
    have hu : MonoAt (face (dir 1 3) (↑(n+3:ℕ)) P) n 1 := by
      apply monoAt_of_unique hz
      intro d hd
      obtain ⟨hd,hw⟩ := mem_face_iff.mp hd
      have hj := hp d hd
      have hl := hf d hd
      rw [wt_ordinary,degree_pair] at hj
      rw [wt_dir] at hl hw
      exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
    obtain ⟨k,_,heq⟩ := hu
    exact ⟨k,by rwa [pow_one] at heq⟩
  have hy : Bound (dir 1 3) (y K+cubic u v b w) (dir 1 3 1) :=
    (offset u v b w).bound (by decide) (by decide)
  have h0 : wt (dir 1 3) (idx (n+3) 0) = (↑(n+3:ℕ)) := by simp [wt_dir]
  have h1 : wt (dir 1 3) (idx n 1) = (↑(n+3:ℕ)) := by simp [wt_dir]
  rw [← entry_face h0,← entry_face h1,slide,ht.face_subst (bound_x _ _) hy,map_add,
    (isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same,
    (isWeightedHomogeneous_X K _ 1).weightedHomogeneousComponent_same,dir_one,triple_face,hk,
    ← x,← y,
    map_mul,subst_C,map_mul,map_pow,subst_x,subst_y]
  rw [show x K^n * (y K + C w*x K^3) = x K^n*y K+C w*(x K^(n+3)*y K^0) by
    rw [pow_add,pow_zero]; ring]
  simp only [entry_scale,entry_add,entry_xy_one,entry_xy]
  simp [mul_comm]

theorem border_row (g : End h e P) (hm : Mode h) (hp : Bound ordinary P (↑(32*e:ℕ)))
    (he : 2 ≤ e) (hb : Bound (inward 4 1)
      (slide (cubic u v b w) (turn (↑(32*e:ℕ)) P)) (-(↑(32*e:ℕ):ℤ))) :
    entry (out (32*e) (cubic u v b w) P) (e-1) 0 =
      w*entry (out (32*e) (cubic u v b w) P) e 1 := by
  unfold out inward
  unfold inward at hb
  rw [hb.dir_entry (i := 33*e-4+3) (by decide) (by omega),
    hb.dir_entry (i := 33*e-4) (by decide) (by omega)]
  exact low_row hp.turn_bound (g.high hm hp) he (by omega)

end J2.ThreeEightyFour.Atlas

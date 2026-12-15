module

public import J2.OuterFour.Project
public import J2.Physical.Center

/-! # Recentering the two reverse axes preserves the fourteenfold stage -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V W : Plane K} {J a b w z c d : K}
    {p q e g N A B F L D M f u v : K[X]} {m n k i j : ℕ}

open GD Approx Opposite SevenPairs

open Physical

omit [CharZero K] [IsAlgClosed K] in
theorem shifted_focus (h : Bound (inward ↑(1:ℕ) ↑(2:ℕ)) P (-((↑(1:ℕ):ℤ)*n))) (a : K) :
    focus 1 2 n (J2.tilt a P) = J2.tilt a (focus 1 2 n P) := by
  have hx (l : ℤ) : reindex (inward 1 2) l 1 (x K) = x K^(l-(-2)).toNat := by
    simpa using reindex_xy (inward 1 2) l 1 0 (1:K)
  have hy : reindex (inward 1 2) (inward 1 2 1) 1 (y K) = y K := by
    simpa using reindex_xy (inward 1 2) (inward 1 2 1) 0 1 (1:K)
  have ht : reindex (inward 1 2) (inward 1 2 0) 1 (x K) = 1 := by rw [hx]; simp
  have hb : Bound (inward 1 2) (shiftY 1 a) (inward 1 2 1) :=
    bound_shiftY (by decide) a
  have hu : reindex (inward 1 2) (inward 1 2 1) 1 (shiftY 1 a) = shiftY 1 a := by
    rw [shiftY,pow_one,map_add,hy,reindex_C_mul,hx]
    simp
  rw [focus,J2.tilt,h.reindex_subst (bound_x _ _) hb ht]
  erw [hu]
  rfl

omit [CharZero K] [IsAlgClosed K] in
theorem shifted_face (h : Bound (inward 1 2) P (-((1:ℤ)*n))) (a : K) :
    front (J2.tilt a P) n 1 2 = front P n 1 2 := by
  have hx : face (inward 1 2) (inward 1 2 0) (x K) = x K :=
    (MvPolynomial.isWeightedHomogeneous_X K (inward 1 2) 0).weightedHomogeneousComponent_same
  have hy : face (inward 1 2) (inward 1 2 1) (y K) = y K :=
    (MvPolynomial.isWeightedHomogeneous_X K (inward 1 2) 1).weightedHomogeneousComponent_same
  have hb : Bound (inward 1 2) (shiftY 1 a) (inward 1 2 1) :=
    bound_shiftY (by decide) a
  have hu : face (inward 1 2) (inward 1 2 1) (shiftY 1 a) = y K := by
    rw [shiftY,pow_one,map_add,hy,((bound_x _ _).C_mul a).face_zero
      (by decide : inward 1 2 0 < inward 1 2 1),add_zero]
  change face (inward 1 2) (-((1:ℤ)*n)) _ = _
  rw [J2.tilt,h.face_subst (bound_x _ _) hb,hx,hu,subst_id]
  rfl

omit [CharZero K] [IsAlgClosed K] in
theorem shifted (s : Stage P Q a g) (e : K) :
    Stage (J2.tilt e P) (J2.tilt e Q) a g := by
  have ht := s.tie
  have hU : lower (J2.tilt e P) = J2.tilt e (lower P) := shifted_focus ht.first _
  have hV : upper (J2.tilt e Q) = J2.tilt e (upper Q) := shifted_focus ht.second _
  have he : MvPolynomial.pderiv 1 (shiftY 1 e) = 1 := by simp [shiftY,x,y]
  refine ⟨s.sep,⟨ht.ap,ht.bp,ht.coprime,ht.first.tilt (by decide) _,
    ht.second.tilt (by decide) _,?_⟩,s.monic,s.degree,by rw [hU,border_tilt,s.first],
    by rw [hV,border_tilt,s.second],?_,s.clock,?_⟩
  · rw [shifted_face ht.first,shifted_face ht.second]
    exact ht.wide
  · obtain ⟨J,hn,hj⟩ := s.equation
    refine ⟨J,hn,?_⟩
    rw [hU,hV,J2.tilt,localJac_subst_y,hj,map_mul,subst_C,map_pow,subst_x,he,mul_one]
  intro z m hm hp
  have h (A : Plane K) : center z (J2.tilt e A) = J2.tilt e (center z A) := by
    simp [center,J2.tilt,shiftY,subst_subst,add_left_comm,add_assoc,add_comm]
  rw [hU,hV,h,h]
  exact (s.child z m hm hp).shift (by simp [shiftY]) he

omit [CharZero K] [IsAlgClosed K] in
theorem frame (s : Stage P Q a g) (h : Input P Q R f J a b) : Frame 24 6 b P :=
  ⟨h.rimP,h.levelP,by decide,s.tie.first⟩

theorem estimates (s : Stage P Q a g) (h : Input P Q R f J a b) :
    let p := coeffX (chart 24 6 b P)
    (Physical.second (p 0) (p 1) (p 2)).natDegree ≤ 40 ∧
    (Physical.third (p 0) (p 1) (p 2) (p 3)).natDegree ≤ 60 := by
  have hq : Starts (center a Q) 8 := row_center_starts
    (h.second.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.second,order_pow h.monic.ne_zero,h.light])
  have hj : localJac 32 24 (center a Q) (center a P) = MvPolynomial.C (-J)*x K^53 := by
    rw [localJac_swap,map_neg,neg_mul]
    exact congrArg Neg.neg (h.centered a)
  obtain ⟨T,ht⟩ := Physical.light h.sep hq hj (neg_ne_zero.mpr h.jn)
  exact ⟨(frame s h).quadratic ht,(frame s h).cubic ht⟩

omit [CharZero K] [IsAlgClosed K] in
theorem translate (s : Stage P Q a g) (h : Input P Q R f J a b) (he : b = 2*c) :
    subst (x K*shiftY 1 c) (y K^2-MvPolynomial.C c^2*x K^2) (chart 24 6 b P) =
      shiftY 1 c^6*lower (J2.tilt c P) := by
  have hh : plug b (chart 24 6 b P) = y K^6*lower P := (frame s h).relation
  have ht := congrArg (J2.tilt c) hh
  have hs : subst (x K) (shiftY 1 c) (square b) = y K^2-MvPolynomial.C c^2*x K^2 := by
    rw [square,map_sub,map_pow,map_mul,map_mul,subst_y,subst_C,subst_x,he,map_mul,
      map_ofNat,shiftY,pow_one]
    ring
  rw [plug,J2.tilt,subst_subst,hs,map_mul,subst_x,subst_y,map_mul,map_pow,subst_y] at ht
  rw [lower,shifted_focus s.tie.first]
  exact ht

end J2.OuterFour

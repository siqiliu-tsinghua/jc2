module

public import J2.TwoThirtyOne.Twin
public import J2.Poles.SingleOrbit
public import J2.Poles.SplitTriple
public import J2.Poles.CappedMoment
public import J2.Local.Unpad

/-! # A quartic test with prescribed leading terms at both ends -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyOne
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {z : K}

def quad (K : Type*) [Field K] := y K * (y K - C 1)

def weight (a d : K) := quad K * (quad K - C a * (x K * y K) + C d * x K)

def backward (a d : K) :=
  y K*(y K - x K)*(y K*(y K - x K) - C a*y K + C d*x K)

theorem quad_level (b : ℤ) : Bound (dir b 1) (quad K) 2 :=
  (bound_y K _).mul ((bound_y K _).sub ((bound_C _ _).mono (by simp)))

theorem weight_level (a d : K) : Level (dir 1 1) (weight a d) 4 :=
  (quad_level 1).mul (((quad_level 1).sub
    (((bound_x K _).mul (bound_y K _)).C_mul _)).add (((bound_x K _).C_mul _).mono (by decide)))

theorem weight_second (d : K) : Level (dir 2 1) (weight 0 d) 4 := by
  rw [weight,map_zero,zero_mul,sub_zero]
  exact (quad_level 2).mul ((quad_level 2).add ((bound_x K _).C_mul _))

theorem weight_face (d : K) :
    faceCol (dir 2 1) 4 (weight 0 d) = Polynomial.X^2*(Polynomial.X^2+Polynomial.C d) := by
  have hy := bound_y K (dir 2 1)
  have hx := bound_x K (dir 2 1)
  have hq : face (dir 2 1) 2 (quad K) = y K * y K := by
    have h := hy.face_mul (hy.sub ((bound_C _ 1).mono (by decide)))
    rw [map_sub,(bound_C _ _).face_zero (by decide),sub_zero,
      (isWeightedHomogeneous_X K (dir 2 1) 1).weightedHomogeneousComponent_same] at h
    exact h
  have hd := (quad_level (K := K) 2).face_mul ((quad_level 2).add (hx.C_mul d))
  have hu : IsWeightedHomogeneous (dir 2 1) (C d*x K) 2 :=
    (isWeightedHomogeneous_X K _ 0).C_mul d
  rw [map_add,hq,hu.weightedHomogeneousComponent_same] at hd
  rw [weight,map_zero,zero_mul,sub_zero,faceCol,show (4:ℤ) = 2+2 by decide,hd]
  simp [sq]

theorem reverse_weight (a d : K) : invert 1 4 (weight a d) = backward a d := by
  let w := dir 1 1
  have hy : reindex w 1 1 (y K) = y K := by
    simpa [w] using reindex_xy (dir 1 1) 1 0 1 (1:K)
  have hx : reindex w 2 1 (x K) = x K := by
    simpa [w] using reindex_xy (dir 1 1) 2 1 0 (1:K)
  have hxy : reindex w 2 1 (x K*y K) = y K := by
    simpa [w] using reindex_xy (dir 1 1) 2 1 1 (1:K)
  have hq : reindex w 2 1 (quad K) = y K*(y K - x K) := by
    have hb : Bound w (y K) 1 := bound_y K _
    have ht := hb.reindex_mul (hb.sub ((bound_C w 1).mono (by decide))) 1
    rw [map_sub,hy,reindex_C,map_one,one_mul,show (1:ℤ).toNat = 1 by decide,pow_one] at ht
    exact ht
  have hb : Bound w (quad K - C a * (x K*y K) + C d*x K) 2 :=
    ((quad_level 1).sub (((bound_x _ _).mul (bound_y _ _)).C_mul a)).add
      (((bound_x K _).C_mul d).mono (by decide))
  have ht := (quad_level 1).reindex_mul hb 1
  change reindex w (2+2) 1 _ = reindex w 2 1 _ * reindex w 2 1 _ at ht
  rw [map_add,map_sub,hq,reindex_C_mul,reindex_C_mul,hx,hxy] at ht
  exact ht

private theorem first_piece {U : Plane K} (t : K) (hu : Bound (inward 5 7) U (-6)) :
    let A := C t*y K + U
    Bound (inward 5 7) A (-5) ∧ initialCol A 5 7 1 = Polynomial.C t * Polynomial.X := by
  have h := ((bound_y K (inward 5 7)).C_mul t).add (hu.mono (by decide))
  have hw := (isWeightedHomogeneous_X K (inward 5 7) 1).C_mul t
  refine ⟨h,?_⟩
  change border (reindex (inward 5 7) (inward 5 7 1) 1 _) = _
  rw [h.border_reindex,map_add,hu.face_zero (by decide),add_zero,hw.weightedHomogeneousComponent_same]
  change col _ = _
  rw [map_mul,col_C,col_y]

theorem weight_lead (a d : K) (hz : z = 0 ∨ z = 1) :
    MomentLead 5 7 2 (center z (weight a d)) := by
  let t := z+z-1
  let U := y K^2
  let V := U-C a*(x K*(y K+C z))+C d*x K
  have ht : t^2 = 1 := by rcases hz with rfl|rfl <;> simp [t]
  have he : center z (weight a d) = (C t*y K+U)*(C t*y K+V) := by
    rcases hz with rfl|rfl <;> simp [weight,quad,center,U,V,t] <;> ring
  have hu : Bound (inward 5 7) U (-6) := ((bound_y K _).pow 2).mono (by decide)
  have hv : Bound (inward 5 7) V (-6) :=
    (hu.sub ((((bound_x K _).mul (((bound_y K _).mono (by decide)).add (bound_C _ z))).C_mul a).mono
      (by decide))).add (((bound_x K _).C_mul d).mono (by decide))
  obtain ⟨h₀,e₀⟩ := first_piece t hu
  obtain ⟨h₁,e₁⟩ := first_piece t hv
  have h₀' : Bound (inward (5:ℕ) (7:ℕ)) (C t*y K+U) (-((↑(5:ℕ):ℤ)*↑(1:ℕ))) := h₀
  have h₂ := h₀'.initial_mul (n := 1) h₁
  rw [he]
  refine ⟨h₂.1,h₂.2.trans ?_⟩
  rw [e₀,e₁,mul_mul_mul_comm,← sq,← map_pow,ht,map_one,one_mul,sq]

theorem back_zero (a d : K) : ∃ W : Plane K,
    zoom 1 1 (center 0 (backward a d)) = x K^3*W := by
  refine ⟨y K*(y K-1)*(x K*y K*(y K-1)-C a*y K + C d),?_⟩
  simp [zoom,center,backward]
  ring

theorem back_other (a b : K) : ∃ W : Plane K,
    zoom 1 1 (center a (backward a (a*(1-b)))) = x K^1*W ∧
      (border W).eval b = 0 := by
  let Z := x K*y K+C a
  refine ⟨Z*(Z-x K)*(C a*(y K-C b)+x K*y K*(y K-1)),?_,?_⟩
  · simp [zoom,center,backward,Z]
    ring
  · simp [Z]

end J2.TwoThirtyOne

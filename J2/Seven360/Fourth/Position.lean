module

public import J2.Seven360.Fourth.Pairing

/-! # Translation respecting both caps -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


omit [CharZero K] [IsAlgClosed K] in
theorem Satellite.move (t : Satellite P Q A) (B : K[X]) (hb : B.eval 0 = 0) :
    Satellite (translateY B P) (translateY B Q) (A-B) := by
  have he : (A-B).eval 0 = A.eval 0 := by rw [eval_sub,hb,sub_zero]
  have hh (W : Plane K) : translateY (A-B) (translateY B W) = translateY A W := by
    simp [translateY,subst_subst,subst_along,add_assoc]
  refine ⟨he.trans_ne t.ne,?_,?_,?_⟩
  · rw [translateY_border hb,he,t.shape]
  · rw [hh];exact t.first
  rw [hh];exact t.second

omit [CharZero K] [IsAlgClosed K] in
theorem InnerMap.move (t : InnerMap P Q U V α β) (B : K[X]) :
    InnerMap (translateY (X*B) P) (translateY (X*B) Q) (translateY B U) (translateY B V) α β := by
  have h₀ : Bound (inward 1 1) (along B) 0 := by intro d _;rw [wt_inward];omega
  have h₁ : Bound (inward 1 1) (along (X*B)) (-1) := by
    rw [map_mul,along_X]
    exact (bound_x _ _).mul h₀
  have hh (W : Plane K) : zoom 1 1 (translateY (X*B) W) = translateY B (zoom 1 1 W) := by
    simp [translateY,zoom,subst_subst,subst_along,mul_add]
  refine ⟨t.left.subst (bound_x _ _) ((bound_y _ _).add h₁),?_,?_,t.unit,t.unit'⟩
  · rw [hh]
    simpa only [translateY,map_mul,map_pow,subst_C,subst_x] using congrArg (translateY B) t.first
  rw [hh]
  simpa only [translateY,map_mul,map_pow,subst_C,subst_x] using congrArg (translateY B) t.second

omit [CharZero K] [IsAlgClosed K] in
theorem Exterior.move (t : Exterior P Q) (hb : B.eval 0 = 0) (hd : B.natDegree ≤ 6) :
    Exterior (translateY B P) (translateY B Q) := by
  have hh : Bound (dir 1 6) (y K+along B) 6 := (bound_y _ _).add (along_degree hd _)
  obtain ⟨f,J,h⟩ := t.pair
  refine ⟨⟨t.monic.bound.translateY B,(t.monic.bound.translateY_top _).trans t.monic.top⟩,
    t.first.subst (bound_x _ _) hh,t.second.subst (bound_x _ _) hh,f,J,
    h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    (translateY_border hb _).trans h.first,(translateY_border hb _).trans h.second,h.jn,?_⟩
  rw [translateY,localJac_subst_y,h.equation]
  simp [along_dy,y]

omit [IsAlgClosed K] in
theorem Exterior.depress (t : Exterior P Q) (u : K) :
    ∃ B : K[X], B.eval 0 = u ∧ (X*B).natDegree ≤ 6 ∧
      (slice (translateY (X*B) P) 47).natDegree ≤ 1 := by
  let F := slice P 47
  have hd : F.natDegree ≤ 6 := t.first.slice_degree (by decide)
  let H := C ((48:K)⁻¹)*(C (F.eval 0)-F)
  have hh : X ∣ H := X_dvd_iff.mpr (by simp [H,coeff_zero_eq_eval_zero])
  obtain ⟨G,hG⟩ := hh
  let v := u-G.eval 0
  have he : X*(G+C v) = H+C v*X := by rw [hG];ring
  refine ⟨G+C v,by simp [v],?_,?_⟩
  · rw [he]
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans
      ((natDegree_sub_le ..).trans (max_le (by simp) hd))) ((natDegree_C_mul_le ..).trans
        (by rw [natDegree_X];decide))
  have hi : (48:K[X])*C ((48:K)⁻¹) = 1 := by
    rw [← map_ofNat C 48,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  have hx : slice (translateY (X*(G+C v)) P) 47 = C (F.eval 0) + C ((48:K)*v)*X := by
    rw [Light.shift_lead (m := 47) t.monic.bound,he]
    have ht : slice P (47+1) = 1 := t.monic.top
    rw [ht,map_mul,map_ofNat]
    change F+((↑(47:ℕ):K[X])+1)*(C ((48:K)⁻¹)*(C (F.eval 0)-F)+C v*X)*1 = _
    push_cast
    linear_combination (C (F.eval 0)-F)*hi
  rw [hx]
  exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le ..).trans natDegree_X.le)

end Fourth

end J2.Seven360

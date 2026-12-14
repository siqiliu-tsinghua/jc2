module

public import J2.TwoForty.Eleven.Upper

/-! # Reading the normalized variations from the highest angular coefficients -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven
open Polynomial

variable {K : Type*} [Field K] {P Q A B : Plane K} {b t κ a d e c u v : K}
    {m n i j k r : ℕ} {f g S T W U : Polynomial K}


theorem lead_sub (d a : K) (m : ℕ) (f g : Polynomial K) (i : ℕ) :
    lead d a m (f-g) i = lead d a m f i-lead d a m g i := by
  simp only [lead,Good.coeff_dilate,coeff_reflect,coeff_C_mul,coeff_sub,mul_sub,sub_mul]

theorem lead_scale (d a : K) (m : ℕ) (f : Polynomial K) (c : K) (i : ℕ) :
    lead d a m (C c*f) i = c*lead d a m f i := by
  simp only [lead,Good.coeff_dilate,coeff_reflect,coeff_C_mul]
  ring

theorem lead_op (d a : K) (f : Polynomial K) (hi : i ≤ 3*r) (h : j ≤ r) :
    lead d a (3*r) (op (r-j) f) i =
      (step r i+(j:K))*lead d a (3*r) f i := by
  rw [lead_eq _ _ _ hi,lead_eq _ _ _ hi,op_coeff,Nat.cast_sub hi,Nat.cast_sub h,step]
  push_cast
  ring

theorem lead_first (d a : K) (hi : i ≤ 3*r) (ht : t ≠ 0) (f : Polynomial K) :
    t⁻¹*lead d a (3*r) (C t*op r f) i = step r i*lead d a (3*r) f i := by
  have he := lead_op d a f hi (Nat.zero_le r)
  simp only [Nat.sub_zero,Nat.cast_zero,add_zero] at he
  rw [lead_scale,← mul_assoc,inv_mul_cancel₀ ht,one_mul,he]

theorem lead_second (d a t : K) (hi : i ≤ 3*r) (hr : 1 ≤ r) (f S : Polynomial K) :
    lead d a (3*r) (second t r f S) i = 2*lead d a (3*r) S i-
      t^2*(step r i+1)*step r i*lead d a (3*r) f i := by
  rw [second,lead_sub,← map_ofNat C (n := 2),← map_pow,lead_scale,lead_scale,
    lead_op _ _ _ hi hr,show lead d a (3*r) (op r f) i = step r i*lead d a (3*r) f i by
      simpa using lead_op d a f hi (Nat.zero_le r)]
  push_cast
  ring

theorem lead_third (d a t : K) (hi : i ≤ 3*r) (hr : 2 ≤ r) (f S W : Polynomial K) :
    lead d a (3*r) (third t r f S W) i =
      6*lead d a (3*r) W i-6*t*(step r i+2)*lead d a (3*r) S i+
      2*t^3*(step r i+2)*(step r i+1)*step r i*lead d a (3*r) f i := by
  rw [third,lead_sub,lead_sub,← map_ofNat C (n := 6),← map_ofNat C (n := 3),
    ← map_mul,← map_pow,lead_scale,lead_scale,lead_scale,lead_op _ _ _ hi hr,
    lead_op _ _ _ hi hr,lead_second _ _ _ hi (by omega),
    lead_op _ _ _ hi (by omega : 1 ≤ r),show lead d a (3*r) (op r f) i = step r i*lead d a (3*r) f i by
      simpa using lead_op d a f hi (Nat.zero_le r)]
  push_cast
  ring

theorem two_read (hd : d ≠ 0) (ht : t ≠ 0) (hf : f.natDegree ≤ 3*r) (hu : U.natDegree ≤ 13)
    (he : 5*second t r f S = act r f U) (hr : 1 ≤ r) (hi : i ≤ 3*r) (a u v : K) :
    rowTwo r (lead d a (3*r) f) (data d t U u v) i = 10*t⁻¹^2*lead d a (3*r) S i := by
  have hx := congrArg (fun z => lead d a (3*r) z i) he
  rw [← map_ofNat C (n := 5),lead_scale,lead_second d a t hi hr] at hx
  rw [rowTwo,upper_eq hd hu hf hi,show (data d t U u v).s = 1 from rfl]
  field_simp
  linear_combination -hx

theorem side_read (d a : K) (hf : f.natDegree ≤ 3*r) (hi : i < 3*r)
    (he : 4*X*W = side r f u v+C c*X) :
    4*lead d a (3*r) W i =
    (11*(r:K)+4-4*i)*(if i = 0 then 0 else lead d a (3*r) f (i-1))*d*u+
    (10*(r:K)-4*i)*lead d a (3*r) f i*v := by
  have hz : (if i = 0 then 0 else lead d a (3*r) f (i-1))*d =
      a*f.coeff (3*r-i+1)*d^i := by
    by_cases h : i = 0
    · subst i
      simp [coeff_eq_zero_of_natDegree_lt (show f.natDegree < 3*r+1 by omega)]
    rw [ite_eq_right h,lead_eq _ _ _ (by omega),show 3*r-(i-1) = 3*r-i+1 by omega,
      mul_assoc _ (d^_) d,← pow_succ,Nat.sub_add_cancel (by omega)]
  have h₁ := congrArg (fun z : Polynomial K => z.coeff (3*r-i+1)) he
  rw [side,mul_assoc 4 X,mul_assoc (C v) X,coeff_add,coeff_add,
    ← map_ofNat C (n := 4),← map_natCast C (n := r),← map_ofNat C (n := 2),← map_mul] at h₁
  simp only [coeff_C_mul,coeff_X_mul,coeff_sub,GD.radial_coeff,coeff_X,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi.le] at h₁
  push_cast at h₁
  rw [ite_eq_right (show 3*r-i ≠ 0 by omega),mul_zero,add_zero] at h₁
  rw [mul_assoc _ _ d,hz,lead_eq _ _ _ hi.le,lead_eq _ _ _ hi.le]
  linear_combination a*d^i*h₁

theorem three_read (hd : d ≠ 0) (ht : t ≠ 0) (hf : f.natDegree ≤ 3*r)
    (hu : U.natDegree ≤ 13) (he : 5*second t r f S = act r f U)
    (h₃ : 4*X*third t r f S W = side r f u v+C c*X)
    (hr : 2 ≤ r) (hi : i < 3*r) (a : K) :
    rowThree r (lead d a (3*r) f) (data d t U u v) i =
      120*t⁻¹^3*lead d a (3*r) W i := by
  have hz := side_read d a hf hi h₃
  rw [lead_third d a t hi.le hr] at hz
  rw [rowThree,two_read hd ht hf hu he (by omega) hi.le,
    show (data d t U u v).u = d*t⁻¹^3*u from rfl,
    show (data d t U u v).v = t⁻¹^3*v from rfl,show (data d t U u v).s = 1 from rfl]
  field_simp
  linear_combination -5*hz

theorem series_read (hd : d ≠ 0) (ht : t ≠ 0) (hf : (border P).natDegree = 3*r)
    (hu : U.natDegree ≤ 13) (h₁ : coeffX P 1 = C t*op r (border P))
    (h₂ : 5*second t r (border P) (coeffX P 2) = act r (border P) U)
    (h₃ : 4*X*third t r (border P) (coeffX P 2) (coeffX P 3) =
      side r (border P) u v+C c*X) (hr : 3 ≤ r) (a : K) :
    EqualAt 7 (series r (lead d a (3*r) (border P)) (data d t U u v))
      (physical d a t (3*r) P) := by
  simp only [EqualAt,series,physical,coeffX_zero,h₁]
  refine ⟨fun _ _ => trivial,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · exact (lead_first d a (by omega : i ≤ 3*r) ht _).symm
  · exact two_read hd ht hf.le hu h₂ (by omega) (by omega) a u v
  exact three_read hd ht hf.le hu h₂ h₃ (by omega) (by omega) a

end J2.TwoForty.AtEleven

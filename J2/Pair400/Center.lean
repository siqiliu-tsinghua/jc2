module

public import J2.Pair400.Twin

/-! # 校正两个九重中心并保持局部权界 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

variable {A : ℤ}

theorem move_origin (h : Bound (inward 1 2) P A) (hp : p.eval 0 = 0) :
    Bound (inward 1 2) (translateY p P) A := by
  have hd : X ∣ p := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,hp])
  obtain ⟨q,rfl⟩ := hd
  rw [translateY,map_mul,along_X]
  have hv : Bound (inward 1 2) (along q) 0 := Residue.nonpos (along q) 1 2
  exact h.subst (bound_x K _) ((bound_y K _).add (((bound_x K _).mul hv).mono (by decide)))

theorem Raised.at_zero (h : Raised f n P R) (hf : f.eval 0 ≠ 0) :
    border R = C (f.eval 0 ^ n) * (border P).comp (C (f.eval 0 ^ 5)⁻¹ * X) := by
  have he := congrArg border h
  simp only [scaleY,border_subst,map_mul,border_along,border_y,eval_pow] at he
  have hh := congrArg (fun p : K[X] => p.comp (C (f.eval 0 ^ 5)⁻¹ * X)) he
  rwa [comp_assoc,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,
    mul_inv_cancel₀ (pow_ne_zero _ hf),map_one,one_mul,comp_X,mul_comp,C_comp] at hh

structure Close (R : Plane K) (r : ℕ) (a : K) : Prop where
  edge : ∃ c : K, c ≠ 0 ∧ border R = C c*(X+C a)^r*X^(9*r)
  low : Bound (inward 1 2) R (-((9:ℤ)*r))

theorem EndAt.close (h : EndAt P U r z) (hr : Raised f (5*r) U R)
    (hf : f.eval 0 ≠ 0) (hp : p.eval 0 = f.eval 0 ^ 5 * z) :
    Close (translateY p R) r (p.eval 0) := by
  let u := f^5*C z
  let v := p-u
  have he : u+v = p := by unfold v; ring
  have hv : v.eval 0 = 0 := by simp [v,u,hp]
  have hl : Bound (inward 1 2) (translateY (C z) U) (-((9:ℤ)*r)) := by
    rw [translateY,along_C]
    exact h.low
  have ht : Raised f (5*r) (translateY (C z) U) (translateY u R) := hr.translate _
  rw [← he,translate_sum,he]
  refine ⟨?_,move_origin (ht.inward_bound hf (by decide) hl) hv⟩
  obtain ⟨a,ha,hd⟩ := h.edge
  have hu : border (translateY (C z) U) = C a*((X+C z)*X^9)^r := by
    rw [translateY,border_subst,hd,map_add,border_y,border_along,eval_C,mul_comp,C_comp,
      pow_comp,mul_comp,X_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  let t := (f.eval 0 ^ 5)⁻¹
  have hn : t ≠ 0 := inv_ne_zero (pow_ne_zero 5 hf)
  have hh : C t*X+C z = C t*(X+C (p.eval 0)) := by
    rw [hp,mul_add,← map_mul,← mul_assoc,show t*f.eval 0^5 = 1 from
      inv_mul_cancel₀ (pow_ne_zero _ hf),one_mul]
  refine ⟨(f.eval 0 ^ (5*r))*a*(t*t^9)^r,by positivity,?_⟩
  rw [translateY_border hv,ht.at_zero hf,hu]
  change _ * (C a*((X+C z)*X^9)^r).comp (C t*X) = _
  rw [mul_comp,C_comp,pow_comp,mul_comp,add_comp,X_comp,C_comp,pow_comp,X_comp,hh,
    mul_pow (C t) X 9,show (C t*(X+C (p.eval 0))*(C t^9*X^9)) =
    (C t*C t^9)*((X+C (p.eval 0))*X^9) by ring,mul_pow,mul_pow (X+C (p.eval 0)),pow_mul X 9 r]
  simp only [map_mul,map_pow]
  ring

theorem align (p : K[X]) (hd : d ≠ 0) (z w : K) :
    ∃ q : K[X], q.natDegree ≤ 1 ∧ (p+q).eval 0 = z ∧ (p+q).eval d = w := by
  let a := z-p.eval 0
  let b := (w-p.eval d-a)/d
  refine ⟨C a+C b*X,(natDegree_add_le ..).trans (max_le ?_ ?_),by simp [a],?_⟩
  · simp
  · exact (natDegree_C_mul_le ..).trans (by simp)
  simp only [eval_add,eval_C,eval_mul,eval_X,b,div_mul_cancel₀ _ hd]
  ring

end J2.Pair400

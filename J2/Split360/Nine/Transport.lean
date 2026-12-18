module

public import J2.Split360.Nine.Variation
public import J2.Split360.Nine.FortyFive

/-! # Transport of the first variation through the affine change -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem mix_border (r s : K[X]) (P : Plane K) :
    border (mix r s P)=(border P).comp (C (r.eval 0)*X+C (s.eval 0)) := by
  rw [mix,border_subst,map_add,map_mul,border_along,border_along,border_y]

open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne pderiv_C)

theorem mix_first (r s : K[X]) (P : Plane K) :
    coeffX (mix r s P) 1=(coeffX P 1).comp (C (r.eval 0)*X+C (s.eval 0))+
    (derivative (border P)).comp (C (r.eval 0)*X+C (s.eval 0))*
      (C ((derivative r).eval 0)*X+C ((derivative s).eval 0)) := by
  rw [← border_dx,mix,pderiv_subst,map_add,map_mul,map_mul,border_subst,border_subst,
    border_dx,border_dy,map_add (pderiv 0),pderiv_mul,along_dx,along_dx]
  simp [border_along,x,y]

theorem transport [CharZero K] (ht : mix (revPair b^3) s P =
      along (revPair b^18)*(MvPolynomial.C u*U)) :
    ∃ d, (variation b P).comp (X+C (s.eval 0)) =
      C (2*u)*(coeffX U 1 + d*derivative (border U)) := by
  have h₀ := congrArg border ht
  have h₁ := congrArg (fun T => coeffX T 1) ht
  rw [mix_border,map_mul,border_along,map_mul,border_C] at h₀
  simp [revPair] at h₀
  rw [← border_dx,← border_dx,pderiv_mul,pderiv_mul,pderiv_C,along_dx] at h₁
  simp [border_dx,mix_first,revPair,derivative_pow] at h₁
  have hd := congrArg derivative h₀
  rw [derivative_comp] at hd
  simp at hd
  refine ⟨C (3*b)*X-C ((derivative s).eval 0)-C (b/2)*(X+C (s.eval 0)),?_⟩
  rw [variation,GD.radial,add_comp,mul_comp,mul_comp,C_comp,sub_comp,mul_comp,mul_comp,
    X_comp,h₀,hd]
  rw [hd] at h₁
  have hc : 2*C (b/2)=C b := by
    rw [← map_ofNat C 2,← map_mul,mul_div_cancel₀ _ (by norm_num : (2:K)≠0)]
  norm_num only [ofNat_comp,map_mul,map_ofNat] at h₁ ⊢
  linear_combination 2*h₁ + C u*(X+C (s.eval 0))*derivative (border U)*hc

theorem no_symmetry [CharZero K] [IsAlgClosed K] (hw : Board P Q T b u v J)
    (ht : Light.Deep 6 216 (translateY p (atInfinity 216 P)))
    (hu : Light.Deep 6 360 (translateY p (atInfinity 360 Q)))
    (hn : Normalized P b u F) (hf : Prefix b p f)
    (hs : Symmetric b (translateY f F)) : False := by
  obtain ⟨hd,s,he⟩ := chart_normalized hn (total_bound hw.horizontal.data.left) hf ht
  obtain ⟨d,hv⟩ := transport he
  have hb := congrArg natDegree hv
  rw [natDegree_comp,natDegree_X_add_C,mul_one,
    natDegree_C_mul (mul_ne_zero (by norm_num) hw.firstUnit)] at hb
  exact forbid hw ht hu (hb ▸ variation_low hd hs)

end J2.Split360.Nine

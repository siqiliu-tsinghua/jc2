module

public import J2.Twenty345.Variation.Quiet

/-! # Affine covariance of the three exceptional tests -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

open TwoFiftyFive.Triple ClockReduction
variable {ι K : Type*} [Field K] {s : Finset ι} {x y : ι → K} {m : ι → ℕ}
    {A B F H L G W : K[X]} {z a b c d : K}

theorem Quiet.affine (h : Quiet s x A B) (hxy : ∀ i ∈ s, x i = a+d*y i)
    (hd : d ≠ 0) (hw : W = C c*A.comp (C a+C d*X)) (hb : b ≠ 0)
    (hh : B.comp (C a+C d*X) = C b*H) :
    Quiet s y W H := by
  intro p hp
  let t := C a+C d*X
  let q := p.comp (C d⁻¹*(X-C a))
  have hq : q.natDegree ≤ 2 := by
    unfold q
    rw [natDegree_comp,
      natDegree_C_mul (inv_ne_zero hd),natDegree_X_sub_C,mul_one]
    exact hp
  have he : q.comp t = p := by
    unfold q t
    rw [comp_assoc,mul_comp,C_comp,sub_comp,C_comp,X_comp,add_sub_cancel_left,
        ← mul_assoc,← map_mul,inv_mul_cancel₀ hd,map_one,one_mul,comp_X]
  have hl : act (B.comp t) (q.comp t) = (act B q).comp t*C d := by
    have ht : derivative t = C d := by simp [t,derivative_mul]
    change _ = compRingHom t (act B q)*_
    simp only [act,derivative_comp,ht,map_add,map_mul,map_ofNat,coe_compRingHom]
    ring
  rw [he,show B.comp t = C b*H from hh] at hl
  apply mul_left_cancel₀ hb
  rw [mul_zero,← show c*d*(∑ i ∈ s, (act B q).eval (x i)*A.eval (x i)) = 0 by
      rw [h q hq];ring,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have ht : t.eval (y i) = x i := by simp [t,hxy i hi]
  have he' := congrArg (eval (y i)) hl
  rw [eval_mul,eval_C,eval_comp,ht,show act (C b*H) p = C b*act H p by
    rw [act,act,derivative_C_mul];ring,eval_mul,eval_C] at he'
  rw [hw,eval_mul,eval_C,eval_comp,ht]
  linear_combination c*A.eval (x i)*he'

theorem high_comp {F' L' G' : K[X]} (hF : F.Monic) (hd : F.natDegree = 5)
    (hF' : F'.Monic) (hd' : F'.natDegree = 5) (h : d ≠ 0)
    (hf : F.comp (C a+C d*X) = C (d^5)*F') (hl : L.comp (C a+C d*X) = C (d^5)*L')
    (hg : G.comp (C a+C d*X) = C (d^6)*G') :
    (high F L G).comp (C a+C d*X) = C (d^12)*high F' L' G' := by
  let t := C a+C d*X
  let D := L*G^2 %ₘ F
  have hm : D.natDegree < 5 := by
    rw [← hd]
    exact natDegree_modByMonic_lt _ hF (fun e => by rw [e,natDegree_one] at hd;contradiction)
  have hr : (C (d^17)⁻¹*D.comp t).degree < F'.degree := by
    apply degree_lt_degree
    refine (natDegree_C_mul_le ..).trans_lt ?_
    rw [natDegree_comp,hd']
    have ht : t.natDegree ≤ 1 := (natDegree_add_le ..).trans (by simp [h])
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) (by simpa)
  have he : C (d^17)⁻¹*D.comp t+F'*(C (d^12)⁻¹*(high F L G).comp t) = L'*G'^2 := by
    have hp : D+F*high F L G = L*G^2 := modByMonic_add_div _ _
    have hc := congrArg (compRingHom t) hp
    simp only [map_add,map_mul,map_pow,coe_compRingHom] at hc
    rw [hf,hl,hg] at hc
    apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 17 h))
    rw [mul_add,← mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero 17 h),map_one,one_mul,
      mul_left_comm _ F',← mul_assoc (C (d^17)),← map_mul,show d^17*(d^12)⁻¹ = d^5 by field_simp,
      map_pow,map_pow]
    simp only [map_pow] at hc
    linear_combination hc
  have hu := (div_modByMonic_unique _ _ hF' ⟨he,hr⟩).1
  unfold high at hu ⊢
  rw [hu,← mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero 12 h),map_one,one_mul]

end J2.Twenty345.Variation

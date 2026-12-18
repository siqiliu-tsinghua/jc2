module

public import J2.Seven360.Fourth.JetSlope
public import J2.Seven348.Triple.Affine
public import J2.Seven360.Clock

/-! # Normalizing the two marked points on the reduced clock -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


theorem pair (hab : a ≠ b) : nodes ({a,b} : Finset K) = (X-C a)*(X-C b) := by
  simp [nodes,hab]

theorem endsite (hab : a ≠ b) : EndSite (nodes ({a,b} : Finset K)) a (a-b) (a-b)⁻¹ := by
  have he := sub_ne_zero.mpr hab
  rw [pair hab]
  refine ⟨by simp [derivative_mul],he,?_,inv_mul_cancel₀ he⟩
  rw [taylor_mul,map_sub (taylor a),map_sub (taylor a),taylor_C,taylor_C,taylor_X,map_sub]
  ring

theorem adjusted_monic (ha : a ≠ 0) (ht : M.Monic) (hd : M.natDegree = 6) :
    (affineRow a b (a^6)⁻¹ M).Monic := by
  rw [Monic,← coeff_natDegree,change_degree ha (inv_ne_zero (pow_ne_zero _ ha)),hd]
  have he := change_tay (show a*0+b=b by ring) (a^6)⁻¹ M 6
  rw [taylor_zero,← hd,coeff_taylor_natDegree,ht.leadingCoeff,hd] at he
  rw [he]
  field_simp

theorem scaled_clock (hab : a ≠ b)
    (he : 17*derivative (nodes {a,b})*M*G-nodes {a,b}*derivative M*G-
        4*nodes {a,b}*M*derivative G = 1) :
    Clock.operator 17 (affineRow (b-a) a ((b-a)^6)⁻¹ M) (affineRow (b-a) a ((b-a)^7) G) = 1 := by
  let d := b-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  let W := C d*X+C a
  have ht : (nodes ({a,b} : Finset K)).comp W = C (d^2)*span K := by
    simp only [pair hab,mul_comp,sub_comp,X_comp,C_comp,W,d,map_pow,map_sub,span]
    ring
  have hv : (derivative (nodes ({a,b} : Finset K))).comp W = C d*derivative (span K) := by
    simp only [pair hab,derivative_mul,derivative_X,derivative_C,
      W,d,add_comp,mul_comp,sub_comp,X_comp,C_comp,one_comp,zero_comp,span,derivative_one,map_sub]
    ring
  have hh := congrArg (fun A : K[X] => A.comp W) he
  simp only [sub_comp,mul_comp,ofNat_comp,one_comp,ht,hv,map_pow] at hh
  have h₀ : C d^6*C (d^6)⁻¹ = 1 := by
    rw [← map_pow,← map_mul,mul_inv_cancel₀ (pow_ne_zero _ hd),map_one]
  change Clock.operator 17 (affineRow d a (d^6)⁻¹ M) (affineRow d a (d^7) G) = 1
  rw [Clock.operator,change_derivative,change_derivative]
  simp only [affineRow,map_mul,map_pow,Int.cast_ofNat,map_ofNat]
  linear_combination C d^6*C (d^6)⁻¹*hh+h₀

end Fourth

end J2.Seven360

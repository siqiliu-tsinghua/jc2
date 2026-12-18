module

public import J2.Orbit363.Moments

/-! # Nonzero second remainder and a homogeneous system of five short rows -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue

variable {K : Type*} [Field K] {A B Z Y D S H T U V W F G R : K[X]}
    {J u v ν r ω θ a b c d e m n h k t l w : K}


structure Bands (S F G H D : K[X]) (r J h k : K) : Prop where
  ds : S.natDegree = 5
  df : F.natDegree ≤ 4
  dg : G.natDegree ≤ 3
  dh : H.natDegree ≤ 2
  dd : D.natDegree ≤ 1
  cs : S.coeff 5 = 1
  cf : F.coeff 4 = 1
  first : F.coeff 3 = S.coeff 4
  second : F.coeff 2 = S.coeff 3+h
  third : F.coeff 1 = S.coeff 2+S.coeff 4*h+k
  upper : 3*(S*G-F*F)+C r*H = 0
  lower : F*G-S*H = D
  rn : r ≠ 0
  value : G.coeff 3 = 1 → H.coeff 2 = 1 → J = r^3*(10*r-24*D.coeff 1)

variable [CharZero K]

omit [CharZero K] in
private theorem rescale (F : K[X]) (hu : u ≠ 0) :
    ∃ G, G.natDegree = F.natDegree ∧ F = C u*G := by
  refine ⟨C u⁻¹*F,natDegree_C_mul (inv_ne_zero hu),?_⟩
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hu,map_one,one_mul]

namespace Rows
variable (p : Rows A B S T U V W J)
include p

theorem full (h₁ : Amplitude A (X*B) 0) : T.coeff 4 ≠ 0 := by
  intro hh
  have hs := p.ds
  have ht : T.natDegree ≤ 2 := Nat.le_of_lt_succ <|
    GD.degree_drop (Nat.le_of_lt_succ <| GD.degree_drop p.dt hh (by decide))
      (by rw [p.one h₁,hh,zero_mul]) (by decide)
  have hs' : S ≠ 0 := by intro h; simp [h] at hs
  have hu : U = 0 := by
    have hl : (S*U).natDegree ≤ 4 := by
      have := p.dv
      have hh : (4*(S*U)).natDegree ≤ 4 := by
        rw [show 4*(S*U) = V+3*T^2 by rw [p.eqV]; ring]
        compute_degree; omega
      by_cases hz : S*U = 0
      · simp [hz]
      rw [natDegree_mul (by norm_num) hz] at hh
      omega
    by_contra hn
    rw [natDegree_mul hs' hn] at hl
    omega
  have hw := p.dw
  rw [p.eqW,hu,mul_zero,zero_add] at hw
  have hv : V = 0 := by
    by_contra hn
    rw [mul_assoc,natDegree_mul (by norm_num) (mul_ne_zero hs' hn),natDegree_mul hs' hn] at hw
    omega
  exact p.nonzero (by rw [← p.value,p.eqW,hu,hv]; simp)

set_option maxHeartbeats 800000 in
theorem bands (h₁ : Amplitude A (X*B) 0) (h₂ : Amplitude A (X^2*B) v) :
    ∃ F G H D r h k, Bands S F G H D r J h k ∧ v = r*h ∧
      (v = 0 → Amplitude A (X^3*B) 0 → k = 0) := by
  let r := T.coeff 4/2
  have rn : r ≠ 0 := div_ne_zero (p.full h₁) (by norm_num)
  have rt : 2*r ≠ 0 := mul_ne_zero (by norm_num) rn
  have ru : 3*r^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ rn)
  have rv : -4*r^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ rn)
  have rw₀ : 12*r^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ rn)
  obtain ⟨F,df,et⟩ := rescale T rt
  obtain ⟨G,dg,eu⟩ := rescale U ru
  obtain ⟨H,dh,ev⟩ := rescale V rv
  let D := F*G-S*H
  have ew : W = C (12*r^3)*D := by
    rw [p.eqW,et,eu,ev]
    unfold D
    simp only [map_mul,map_pow,map_ofNat,map_neg]
    ring
  have dd : D.natDegree ≤ 1 := by rw [← natDegree_C_mul rw₀,← ew]; exact p.dw
  have ef : T.coeff 4 = 2*r := by unfold r; ring
  have hh : F.coeff 4 = 1 := by
    apply mul_left_cancel₀ rt
    rw [mul_one,← coeff_C_mul,← et,ef]
  let h := v/r
  have he : v = r*h := (mul_div_cancel₀ v rn).symm
  let k := F.coeff 1-S.coeff 2-S.coeff 4*h
  refine ⟨F,G,H,D,r,h,k,⟨p.ds,df.trans_le p.dt,dg.trans_le p.du,dh.trans_le p.dv,
    dd,p.cs,hh,?_,?_,by unfold k; ring,?_,rfl,rn,?_⟩,he,?_⟩
  · apply mul_left_cancel₀ rt
    rw [← coeff_C_mul,← et,p.one h₁,ef]
  · apply mul_left_cancel₀ rt
    rw [← coeff_C_mul,← et,p.two h₁ h₂,ef,he]
    ring
  · have hx := p.eqV
    rw [ev,et,eu] at hx
    apply mul_left_cancel₀ (C_ne_zero.mpr (show 4*r^2 ≠ 0 from
      mul_ne_zero (by norm_num) (pow_ne_zero _ rn)))
    simp only [map_mul,map_pow,map_ofNat,map_neg] at hx ⊢
    linear_combination -hx
  · intro hg hh'
    have hx := p.value
    rw [ew,et,ev,eu,sq] at hx
    rw [show S*(C (12*r^3)*D)+4*(C (2*r)*F)*(C (-4*r^3)*H)+
        3*(C (3*r^2)*G*(C (3*r^2)*G)) =
        C (12*r^3)*(S*D)+C (-32*r^4)*(F*H)+C (27*r^4)*(G*G) by
      simp only [map_mul,map_pow,map_ofNat,map_neg]; ring] at hx
    rw [← hx,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_mul_add_eq_of_natDegree_le p.ds.le dd,
      coeff_mul_add_eq_of_natDegree_le (df.trans_le p.dt) (dh.trans_le p.dv),
      coeff_mul_add_eq_of_natDegree_le (dg.trans_le p.du) (dg.trans_le p.du),p.cs,hh,hg,hh']
    ring
  intro hv h₃
  rw [hv] at h₂
  have hy : F.coeff 1 = S.coeff 2 := by
    apply mul_left_cancel₀ rt
    rw [← coeff_C_mul,← et,p.three h₁ h₂ h₃,ef]
  simp [k,hy,h,hv]

end Rows

end J2.Orbit363

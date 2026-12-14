module

public import J2.LongSeventeen.Factors

/-! # Eliminating the quadratic and normalizing the cubic clock -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial GD Seventeen

variable {K : Type*} [Field K] {P Q R : Plane K} {J : K} {H T D B G S : K[X]}

theorem op_scale (D B G : K[X]) (a b c : K) :
    op (C a*D) (C b*B) (C c*G) = C (a*b*c)*op D B G := by
  unfold op GD.radial
  rw [derivative_C_mul,derivative_C_mul,derivative_C_mul,map_mul,map_mul]
  ring

theorem op_dilate (D B G : K[X]) (a : K) :
    op (Good.dilate a D) (Good.dilate a B) (Good.dilate a G) =
      Good.dilate a (op D B G) := by
  simp only [op,GD.radial,Good.derivative_dilate,map_mul,map_sub,map_ofNat,Good.dilate_X]
  ring

variable [CharZero K]

theorem Factors.initial (h : Factors D B G) :
    28*D.coeff 0*B.coeff 0*G.coeff 0 = 1 ∧
    2*D.coeff 1*B.coeff 0+D.coeff 0*B.coeff 1 = 0 := by
  have he := congrArg (fun f : K[X] => f.coeff 0) h.eqn
  have hf := h.first
  norm_num [op,coeff_sub,coeff_ofNat_mul,sq,convolution,Finset.sum_range_succ,radial_coeff]
    at he hf
  constructor
  · linear_combination he
  apply mul_left_cancel₀ h.dz
  linear_combination hf

theorem Factors.quadratic (h : Factors D B G) (hd : D.natDegree = 2) : False := by
  obtain ⟨hg,hb⟩ := h.initial
  have hd' := h.short hd
  rw [hd',mul_zero,zero_mul,zero_add] at hb
  have hb' := (mul_eq_zero.mp hb).resolve_left h.dz
  have he (n : ℕ) := congrArg (fun f : K[X] => f.coeff n) h.eqn
  have h₁ := he 1
  have h₃ := he 3
  have hs := h.size
  have hl := h.length
  have hz : D.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ht : G.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [op,coeff_sub,coeff_ofNat_mul,convolution,Finset.sum_range_succ,radial_coeff,
    hd',hb',hz,ht,coeff_one] at h₁ h₃
  have hw : G.coeff 1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero h.dz h.bz)
    linear_combination h₁/22
  rw [hw] at h₃
  have hb₃ : B.coeff 3 ≠ 0 := by
    rw [show 3 = B.natDegree by omega,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h.bn
  have hg₀ : G.coeff 0 ≠ 0 := right_ne_zero_of_mul (hg.trans_ne one_ne_zero)
  apply mul_ne_zero (mul_ne_zero h.dz hb₃) hg₀
  linear_combination h₃/16

structure Cubic (D B G : K[X]) : Prop where
  hd : D.natDegree ≤ 3
  hb : B.natDegree ≤ 1
  hg : G.natDegree ≤ 3
  d₀ : D.coeff 0 = 1
  b₀ : B.coeff 0 = 1
  g₀ : G.coeff 0 = 1
  d₁ : D.coeff 1 = 1
  b₁ : B.coeff 1 = -2
  eqn : op D B G = 28

omit [CharZero K] in
theorem scale_degree (A : K[X]) (a b : K) :
    (C a * Good.dilate b A).natDegree ≤ A.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_C_mul,Good.coeff_dilate,coeff_eq_zero_of_natDegree_lt hi,zero_mul,mul_zero]

theorem Factors.cubic (h : Factors D B G) :
    ∃ D B G : K[X], Cubic D B G := by
  obtain ⟨he,hf⟩ := h.initial
  have hl := h.lower
  have hs := h.size
  have hg := h.length
  have hn : D.natDegree ≠ 2 := h.quadratic
  have ht : B.coeff 1 ≠ 0 := by
    rw [show 1 = B.natDegree by omega,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h.bn
  have hd : D.coeff 1 ≠ 0 := by
    intro hz
    rw [hz,mul_zero,zero_mul,zero_add] at hf
    exact mul_ne_zero h.dz ht hf
  let a := D.coeff 0/D.coeff 1
  let b := 28*D.coeff 0*B.coeff 0
  refine ⟨C (D.coeff 0)⁻¹*Good.dilate a D,C (B.coeff 0)⁻¹*Good.dilate a B,
    C b*Good.dilate a G,(scale_degree ..).trans (by omega),
    (scale_degree ..).trans (by omega),(scale_degree ..).trans (by omega),?_,?_,?_,?_,?_,?_⟩
  · simp [Good.coeff_dilate,h.dz]
  · simp [Good.coeff_dilate,h.bz]
  · simpa only [coeff_C_mul,Good.coeff_dilate,b,pow_zero,mul_one] using he
  · rw [coeff_C_mul,Good.coeff_dilate,pow_one]
    unfold a
    have := h.dz
    field_simp
  · rw [coeff_C_mul,Good.coeff_dilate,pow_one]
    unfold a
    have := h.bz
    field_simp
    linear_combination hf
  rw [op_scale,op_dilate,h.eqn,map_one,mul_one]
  have ha : (D.coeff 0)⁻¹*(B.coeff 0)⁻¹*b = 28 := by
    unfold b
    have := h.dz
    have := h.bz
    field_simp
  rw [ha,map_ofNat]

end J2.LongSeventeen

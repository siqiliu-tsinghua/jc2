module

public import J2.Fourteen392.Twin
public import J2.Orbit360.CubicMean

/-! # 第一变分及其次数界 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction
variable {u : Finset K}

open Approx Orbit360

theorem Twelve.first_mean (h : Twelve P Q f J) :
    ∃ B, coeffX P 1 = 3*f^2*B ∧ B.natDegree ≤ 13 := by
  by_cases hn : coeffX P 1 = 0
  · exact ⟨0,by simp [hn]⟩
  have hp := first_row h.first hn
  have hd : f^2 ∣ coeffX P 1 := by
    refine GD.dvd_of_orders (pow_ne_zero _ h.monic.ne_zero) fun z => ?_
    rw [order_pow h.monic.ne_zero]
    rcases (h.orders z).symm with hz|hz
    · rw [hz]
      have ht := h.chart hz (by decide)
      have hc : PowerContact 3 P z (3*4) 1 3 (center z P) :=
        ⟨ht.first,(TwoHundred.central_tie ht).first,fun h' => h'.at_center _⟩
      have := hc.order hp (by decide) (by decide) (by decide)
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with hx|hx
    · rw [hx]; omega
    obtain ⟨_,hc⟩ := TwoHundred.satellite (h.chart hx (by decide))
    have := hc.order hp (by decide) (by decide) (by decide)
    omega
  obtain ⟨b,hb⟩ := hd
  let B := C (3⁻¹:K)*b
  have he : coeffX P 1 = 3*f^2*B := by
    have h₁ : 3*C (3⁻¹:K) = 1 := by
      rw [← map_ofNat C,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
    unfold B
    linear_combination hb-f^2*b*h₁
  refine ⟨B,he,?_⟩
  have hx : (coeffX P 1).natDegree ≤ 37 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [coeffX_coeff]
    by_contra h₁
    have := h.width _ (MvPolynomial.mem_support_iff.mpr h₁)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  have hB : B ≠ 0 := fun hz => hn (by rw [he,hz,mul_zero])
  rw [he,mul_assoc,← map_ofNat C,natDegree_C_mul (by norm_num),
    natDegree_mul (pow_ne_zero _ h.monic.ne_zero) hB,natDegree_pow,h.degree] at hx
  omega

theorem Twelve.primitive (h : Twelve P Q f J) :
    ∃ N : K[X], N.natDegree ≤ 14 ∧
      coeffX P 1 = 3*f*(f*derivative N-3*derivative f*N) := by
  obtain ⟨B,hb,hd⟩ := h.first_mean
  obtain ⟨N,hN⟩ := OuterFour.primitive_one h.monic.ne_zero h.first h.jn h.equation hb
  have ht : (GD.theta 3 1 f N).natDegree ≤ f.natDegree+14 := by
    rw [show GD.theta 3 1 f N = -(X*(f*B)) by rw [GD.theta_eq]; norm_num; linear_combination -X*hN,
      natDegree_neg]
    have hl := natDegree_mul_le (p := f) (q := B)
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  obtain ⟨c,hc⟩ := GD.integral_part (by rw [h.degree]; decide) (by decide) ht
  refine ⟨_,hc,?_⟩
  rw [map_sub,derivative_C_mul,derivative_pow]
  norm_num [map_ofNat]
  linear_combination hb-3*f*hN

variable {N : K[X]}

theorem Twelve.square_dvd (h : Twelve P Q f J) (hz : f.rootMultiplicity z = 4)
    (hp : coeffX P 1 = 3*f*(f*derivative N-3*derivative f*N)) :
    (X-C z)^2 ∣ N := by
  obtain ⟨W,hw,hw'⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h.monic.ne_zero z
  rw [hz] at hw
  have he : f.comp (X+C z) = X^4*W.comp (X+C z) := by
    rw [hw,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have hn : (W.comp (X+C z)).eval 0 ≠ 0 := by
    rw [eval_comp,eval_add,eval_X,zero_add,eval_C]
    rwa [dvd_iff_isRoot] at hw'
  rw [X_sub_C_pow_dvd_iff]
  apply Orbit360.double_zero hn
  have hh : coeffX (center z P) 1 = 3*f.comp (X+C z)*
      (f.comp (X+C z)*derivative (N.comp (X+C z))-
        3*derivative (f.comp (X+C z))*N.comp (X+C z)) := by
    rw [coeffX_center,hp]
    norm_num [mul_comp,sub_comp,derivative_comp,derivative_X_add_C,ofNat_comp]
  rw [← he,← hh]
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [coeffX_coeff]
  by_contra ht
  have := (TwoHundred.central_tie (h.chart hz (by decide))).first _
    (MvPolynomial.mem_support_iff.mpr ht)
  rw [wt_inward,idx_left,idx_right] at this
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem Twin.unit (_h : Twin P Q f J u) (hz : z ∉ u) : (sites u id).eval z ≠ 0 := by
  simp only [sites,eval_prod,eval_sub,eval_X,eval_C,id_eq,Finset.prod_ne_zero_iff]
  exact fun i hi => sub_ne_zero.mpr fun he => hz (he.symm ▸ hi)

theorem Twin.polynomial (h : Twin P Q f J u) :
    ∃ H : K[X], H.natDegree ≤ 6 ∧
      let N := pair 1^2 * sites u id * H
      coeffX P 1 = 3*f*(f*derivative N-3*derivative f*N) := by
  obtain ⟨N,hd,hp⟩ := h.primitive
  have hf : pair (1:K)^2 ∣ N := by
    have hc := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (zero_ne_one : (0:K) ≠ 1)).isUnit
    rw [pair,mul_pow]
    have hs := hc.pow.mul_dvd (h.square_dvd h.atZero hp) (h.square_dvd h.atOther hp)
    simpa [map_zero] using hs
  have hs : sites u id ∣ N := by
    obtain ⟨B,hb,_⟩ := h.first_mean
    have he : f*derivative N-3*derivative f*N = f*B := by
      apply mul_left_cancel₀ (mul_ne_zero (show (3:K[X]) ≠ 0 by norm_num) h.monic.ne_zero)
      linear_combination hb-hp
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hn
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hn).isUnit
    intro i hi
    have h₁ := (TwoHundred.simple_top (α := 1)
      (show border P = C 1*f^3 by rw [h.first,map_one,one_mul]) (h.order i hi)).2
    have h₂ : f.eval i = 0 := by
      rw [h.factor,eval_mul,show eval i (sites u id) = 0 from sites_eval id hi,mul_zero]
    apply dvd_iff_isRoot.mpr
    have hx := congrArg (eval i) he
    simpa [IsRoot,h₂,h₁] using hx
  have hc : IsCoprime (pair (1:K)^2) (sites u id) := by
    apply IsCoprime.pow_left
    exact IsCoprime.mul_left (by simpa using Residue.coprime_linear (h.unit h.nz))
      (Residue.coprime_linear (h.unit h.na))
  obtain ⟨H,rfl⟩ := hc.mul_dvd hf hs
  refine ⟨H,?_,hp⟩
  by_cases hz : H = 0
  · simp [hz]
  have hn : pair (1:K) ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ hn) (sites_monic _ _).ne_zero) hz,
    natDegree_mul (pow_ne_zero _ hn) (sites_monic _ _).ne_zero,natDegree_pow,sites_degree,
    h.count,pair,natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X] at hd
  omega

end J2.Fourteen392

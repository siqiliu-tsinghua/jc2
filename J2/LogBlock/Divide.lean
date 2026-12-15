module

public import J2.LogBlock.Rigid

/-! # Cancellation of the common five and separation at the last scale -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {R : Type*} [CommRing R] {P Q U V A B : R[X]} {a b c : R} {i j e n : ℕ}

theorem cancel_monic (hp : P.Monic) (h : C a ∣ P*Q) : C a ∣ Q := by
  let I := Ideal.span ({a} : Set R)
  let φ := Ideal.Quotient.mk I
  have h₀ : φ a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨V,hV⟩ := h
  have hz : Q.map φ = 0 := by
    apply (hp.map φ).isRegular.left
    dsimp only
    rw [← Polynomial.map_mul,hV,Polynomial.map_mul,map_C,h₀,map_zero,zero_mul,mul_zero]
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro i
  apply Ideal.mem_span_singleton.mp
  change Q.coeff i ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← coeff_map,hz,coeff_zero]

theorem Block.pure [IsDomain R] [CharZero R] (h : Block 0 P 1 b U) :
    derivative P = C b*U := by
  have hh := h.equation
  simp only [density,pow_zero,derivative_one,mul_one,mul_zero,sub_zero,one_mul,
    Nat.cast_zero,zero_mul,add_zero,map_mul,map_ofNat,mul_assoc] at hh
  exact mul_left_cancel₀ (by norm_num : (5:R[X]) ≠ 0) hh

theorem Block.reduced [IsDomain R] [CharZero R] (h : Block e P Q b U) :
    ∃ L : R[X], (e:R[X])*Q-4*X^e*derivative Q = 5*L ∧
      X^e*derivative P*Q+P*L = C b*U := by
  have he := h.equation
  rw [density,map_mul,map_ofNat] at he
  have hd : C (5:R) ∣ P*((e:R[X])*Q-4*X^e*derivative Q) := by
    refine ⟨C b*U-X^e*derivative P*Q,?_⟩
    rw [map_ofNat]
    linear_combination he
  obtain ⟨L,hl⟩ := cancel_monic h.first hd
  rw [map_ofNat] at hl
  refine ⟨L,hl,?_⟩
  apply mul_left_cancel₀ (by norm_num : (5:R[X]) ≠ 0)
  linear_combination he-P*hl

section
variable {K : Type*} [Field K] [CharZero K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {F G H : O[X]} {d : O}

theorem Block.separate (h : Block e F G d H) (hd : red d ≠ 0)
    {z : E} (hz : (F.map red).eval z = 0) :
    z^e * (derivative (F.map red)).eval z * (G.map red).eval z ≠ 0 := by
  have hc := (h.regular.map (Polynomial.mapRingHom red)).map (evalRingHom z)
  change IsCoprime (((product e F G).map red).eval z) ((H.map red).eval z) at hc
  simp only [product,Polynomial.map_mul,eval_mul,hz,
    zero_mul,mul_zero,isCoprime_zero_left] at hc
  obtain ⟨L,_,hl⟩ := h.reduced
  have he := congrArg (fun p => (Polynomial.map red p).eval z) hl
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,← derivative_map,
    eval_add,eval_mul,eval_pow,eval_X,eval_C,hz,zero_mul,add_zero] at he
  rw [he]
  exact mul_ne_zero hd hc.ne_zero

theorem Block.off_zero (h : Block 1 F G d H) (hd : red d ≠ 0) :
    red (F.coeff 0) ≠ 0 := by
  rw [← coeff_map,coeff_zero_eq_eval_zero]
  intro he
  exact h.separate hd he (by simp)

end

end J2.LogBlock

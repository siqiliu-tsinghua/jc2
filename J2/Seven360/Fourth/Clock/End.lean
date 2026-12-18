module

public import J2.Seven360.Fourth.Clock.Transfer

/-! # Excluding the two endpoint derivatives by the split prime -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


open Good IsLocalRing TwoTwentyEight OneSixtyEight.Seven

variable {M G : K[X]} {c : K} {σ τ : ℕ → K}

theorem operator_reduce {A : ValuationSubring K} {U V : Polynomial (ResidueField A)}
    (h : RedPoly A M U) (g : RedPoly A G V) :
    RedPoly A (operator 17 M G) (operator 17 U V) := by
  have hs : RedPoly A (span K) (span _) :=
    (RedPoly.var A).mul ((RedPoly.var A).sub (RedPoly.one _))
  simp only [operator,Int.cast_ofNat,map_ofNat]
  exact ((((RedPoly.ofNat A 17).mul hs.deriv).mul h).mul g).sub
    (hs.mul ((h.deriv.mul g).add (((RedPoly.ofNat A 4).mul h).mul g.deriv)))

theorem operator_scale (M G : K[X]) (a b : K) :
    operator 17 (C a*M) (C b*G) = C (a*b)*operator 17 M G := by
  rw [operator,operator,map_mul C,derivative_mul,derivative_mul,derivative_C,derivative_C]
  ring

theorem endpoint_unit (he : operator 17 M G = C c) (hc : c ≠ 0)
    {z : K} (hz : z = 0 ∨ z = 1) : M.eval z ≠ 0 := by
  intro hz'
  apply hc
  have hh := congrArg (Polynomial.eval z) he
  rcases hz with rfl|rfl <;> simpa [operator,span,hz'] using hh.symm

theorem normalized [CharP K 5189] (i j : Fin 5)
    (he : operator 17 M G = C c) (hc : c ≠ 0) (dm : M.natDegree = 6)
    (dg : G.natDegree = 7) (hs : Slopes (fromMark K i) (fromMark K j)
      (M.eval 1/M.eval 0) ((derivative M).eval 0/M.eval 0) ((derivative M).eval 1/M.eval 0) t) :
    False := by
  have ha := endpoint_unit he hc (z := 0) (Or.inl rfl)
  have hb := endpoint_unit he hc (z := 1) (Or.inr rfl)
  have hh : (17:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff K 5189];decide
  let a := (M.eval 0)⁻¹
  let b := -17*M.eval 0/c
  have hn : a ≠ 0 := inv_ne_zero ha
  have hp : b ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hh) ha) hc
  apply obstruct i j (M := C a*M) (G := C b*G) (t := t)
  refine ⟨(natDegree_C_mul hn).trans dm,(natDegree_C_mul hp).trans dg,?_,?_,?_,?_⟩
  · rw [Polynomial.eval_mul,eval_C,inv_mul_cancel₀ ha]
  · rw [Polynomial.eval_mul,eval_C]
    exact mul_ne_zero hn hb
  · simpa [derivative_mul,a,div_eq_mul_inv,mul_comm] using hs
  rw [operator_scale,he,← map_mul,show a*b*c = -17 by dsimp [a,b];field_simp,map_neg,map_ofNat]

theorem defeat [CharZero K] [IsAlgClosed K]
    (hm : M.Monic) (dm : M.natDegree = 6) (dg : G.natDegree = 7) (he : operator 17 M G = 1)
    (hσ : Frame σ) (eσ : value σ 257 = value σ 263)
    (hτ : Frame τ) (eτ : value τ 257 = value τ 263)
    (h : Slopes (sample σ) (sample τ) (M.eval 1/M.eval 0)
      ((derivative M).eval 0/M.eval 0) ((derivative M).eval 1/M.eval 0) t) : False := by
  have hn := ne_zero_of_natDegree_gt (show 0 < G.natDegree by omega)
  have hc := inv_ne_zero (leadingCoeff_ne_zero.mpr hn)
  have hh : operator 17 M (GD.unitLeading G) = C G.leadingCoeff⁻¹ := by
    simpa [GD.unitLeading,he,mul_comm G] using operator_scale M G 1 G.leadingCoeff⁻¹
  obtain ⟨A,hA⟩ := over_prime K ClockSystem.split_prime
  obtain ⟨U,V,r,hU,hV,hr,du,dv,hu⟩ := integral hm (GD.unit_monic hn) dm
    ((GD.unit_degree hn).trans dg) hc hh A
  have hf := (operator_reduce hU hV).eq hr.const hh
  have ha := endpoint_unit hf hu (z := 0) (Or.inl rfl)
  have hb := endpoint_unit hf hu (z := 1) (Or.inr rfl)
  have h₀ := hU.eval (Red.zero A)
  have hu' := h₀.ne ha
  obtain ⟨i,x⟩ := Angular.marks A hσ eσ
  obtain ⟨j,y⟩ := Angular.marks A hτ eτ
  obtain ⟨s,hs⟩ := transport x y ((hU.eval (Red.one A)).divide h₀ ha _ (mul_div_cancel₀ _ hu'))
    ((hU.deriv.eval (Red.zero A)).divide h₀ ha _ (mul_div_cancel₀ _ hu'))
    ((hU.deriv.eval (Red.one A)).divide h₀ ha _ (mul_div_cancel₀ _ hu'))
    (div_ne_zero hb ha) h
  exact normalized i j hf hu du dv hs

end Clock

end Fourth

end J2.Seven360

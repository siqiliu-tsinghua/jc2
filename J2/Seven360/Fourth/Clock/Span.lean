module

public import J2.Seven360.Fourth.Clock.Digits
public import J2.TwoTwentyEight.PairFactor

/-! # Expanding the reduced clock at the two marked points -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


open TwoTwentyEight

variable {P Q R : K[X]}

def ends (x : K × K) : K[X] := C x.1+(C x.2-C x.1)*X

theorem at_ends (x : K × K) : (ends x).eval 0 = x.1 ∧ (ends x).eval 1 = x.2 := by
  simp [ends]

theorem ends_degree (x : K × K) : (ends x).natDegree ≤ 1 := by
  unfold ends
  compute_degree!

theorem ends_mul (x : K × K) (h : ends x + span K*P = 0) : x = 0 ∧ P = 0 := by
  have h₀ := congrArg (Polynomial.eval 0) h
  have h₁ := congrArg (Polynomial.eval 1) h
  simp [span,ends] at h₀ h₁
  have hx : x = 0 := Prod.ext h₀ h₁
  rw [hx,show ends (0 : K × K) = 0 by simp [ends],zero_add] at h
  exact ⟨hx,(mul_eq_zero.mp h).resolve_left span_monic.ne_zero⟩

theorem decompose (h : P.natDegree ≤ n+2) :
    ∃ a R, P = ends a+span K*R ∧ R.natDegree ≤ n := by
  let a := (P.eval 0,P.eval 1)
  have hh : span K ∣ P-ends a := by
    have hp : IsCoprime (X : K[X]) (X-1) := ⟨1,-1,by ring⟩
    exact hp.mul_dvd (X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,eval_sub,(at_ends a).1,sub_self])) (by rw [← C_1]; exact dvd_iff_isRoot.mpr (by simp [IsRoot,a,ends]))
  obtain ⟨R,he⟩ := hh
  refine ⟨a,R,by linear_combination he,?_⟩
  by_cases hR : R = 0
  · simp [hR]
  have hi := natDegree_sub_le P (ends a)
  rw [he,natDegree_mul span_monic.ne_zero hR,span_degree] at hi
  have := ends_degree a
  omega

abbrev Layers (K : Type*) := ℕ → K × K

def four (a b c d : K × K) : Layers K
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def expression (v : Layers K) := ends (v 0)+span K*(ends (v 1)+span K*(ends (v 2)+span K*ends (v 3)))

theorem mother (h : P.natDegree = 6) :
    ∃ v : Layers K, P = expression v ∧ (v 3).1 = (v 3).2 := by
  obtain ⟨a,R,ha,hR⟩ := decompose (n := 4) h.le
  obtain ⟨b,S,hb,hS⟩ := decompose (n := 2) hR
  obtain ⟨c,T,hc,hT⟩ := decompose (n := 0) hS
  let w := T.coeff 0
  have ht : T = ends (w,w) := by
    rw [ends,sub_self,zero_mul,add_zero]
    exact eq_C_of_natDegree_eq_zero (by omega)
  exact ⟨four a b c (w,w),by rw [ha,hb,hc,ht];rfl,rfl⟩

theorem auxiliary (h : P.natDegree = 7) : ∃ v : Layers K, P = expression v := by
  obtain ⟨a,R,ha,hR⟩ := decompose (n := 5) h.le
  obtain ⟨b,S,hb,hS⟩ := decompose (n := 3) hR
  obtain ⟨c,T,hc,hT⟩ := decompose (n := 1) hS
  obtain ⟨d,U,hd,hU⟩ := decompose (P := T) (n := 0) (by omega)
  have ht : T = ends d := by
    by_contra he
    have hu : U ≠ 0 := by intro hz;rw [hd,hz,mul_zero,add_zero] at he;exact he rfl
    have hf := natDegree_sub_le T (ends d)
    rw [show T-ends d = span K*U by linear_combination hd,
      natDegree_mul span_monic.ne_zero hu,span_degree] at hf
    have := ends_degree d
    omega
  exact ⟨four a b c d,by rw [ha,hb,hc,ht];rfl⟩

theorem first_two (v : Layers K) :
    (expression v).eval 0 = (v 0).1 ∧ (expression v).eval 1 = (v 0).2 ∧
    (derivative (expression v)).eval 0 = (v 0).2-(v 0).1-(v 1).1 ∧
    (derivative (expression v)).eval 1 = (v 0).2-(v 0).1+(v 1).2 := by
  simp [expression,span,ends,derivative_mul,sub_eq_add_neg]

end Clock

end Fourth

end J2.Seven360

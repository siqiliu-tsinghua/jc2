module

public import J2.SexticClock.Normalize

/-! # Removing two endpoint jets and expanding the remainder in the span basis -/

@[expose] public section
noncomputable section
namespace J2.SexticClock
open Polynomial DoubleSeven LightEight

variable {K : Type*} [Field K] {A B L M P Q T f₀ : K[X]}
    {x a b c d e f g h u v w r s t j z : K} {n : ℕ}
open TwoTwentyEight hiding Twin

theorem peel (ha : A.natDegree ≤ 4+n) (hb : B.natDegree ≤ 4+n)
    (h₀ : A.eval 0 = B.eval 0) (h₁ : A.eval 1 = B.eval 1)
    (g₀ : (derivative A).eval 0 = (derivative B).eval 0)
    (g₁ : (derivative A).eval 1 = (derivative B).eval 1) :
    ∃ L, L.natDegree ≤ n ∧ A = B+span K^2*L := by
  obtain ⟨Q,hq⟩ := at_both (F := A-B) (by rw [eval_sub,h₀,sub_self])
    (by rw [eval_sub,h₁,sub_self])
  have hd := congrArg derivative hq
  rw [derivative_sub,derivative_mul,derivative_span] at hd
  have hw := congrArg (eval 0) hd
  have hv := congrArg (eval 1) hd
  simp [g₀,g₁,span,V,show (2:K)-1 = 1 by ring] at hw hv
  obtain ⟨L,hl⟩ := at_both hw hv.symm
  rw [hl,← mul_assoc,← sq] at hq
  refine ⟨L,?_,by linear_combination hq⟩
  by_cases hn : L = 0
  · simp [hn]
  have he := (natDegree_sub_le A B).trans (max_le ha hb)
  rw [hq,natDegree_mul (span_monic.pow _).ne_zero hn,natDegree_pow,span_degree] at he
  omega

variable [CharZero K]

private theorem in_V (u v : K) :
    ∃ a c, chord u v = C a+V K*C c := by
  refine ⟨(u+v)/2,(v-u)/2,?_⟩
  have hp : ∀ t : K, C t = 2*C (t/2) := fun t => by
    rw [← map_ofNat (C : K →+* K[X]),← map_mul,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)]
  have hh := hp (u+v)
  have hg := hp (v-u)
  rw [map_add] at hh
  rw [map_sub] at hg
  unfold V chord
  apply mul_left_cancel₀ (show (2:K[X]) ≠ 0 by norm_num)
  linear_combination hh+(2*X-1)*hg

theorem degree_two (hd : L.natDegree ≤ 2) :
    ∃ a b c, L = C a+C b*span K+V K*C c := by
  obtain ⟨a,c,he⟩ := in_V (L.eval 0) (L.eval 1)
  refine ⟨a,L.coeff 2,c,?_⟩
  have hh := quadratic_ends hd
  rw [ends,he] at hh
  linear_combination hh

theorem degree_three (hd : L.natDegree ≤ 3) :
    ∃ d e g h, L = C d+C e*span K+V K*(C g+C h*span K) := by
  obtain ⟨d,g,he⟩ := in_V (L.eval 0) (L.eval 1)
  have hh := cubic_ends hd
  rw [ends,he] at hh
  let P := C (L.coeff 2+L.coeff 3)+C (L.coeff 3)*X
  have hp : P.natDegree ≤ 1 := by unfold P; compute_degree
  obtain ⟨e,h,hu⟩ := in_V (P.eval 0) (P.eval 1)
  have hv := linear_ends hp
  rw [ends,hu] at hv
  refine ⟨d,e,g,h,?_⟩
  unfold P at hv
  linear_combination hh+span K*hv

end J2.SexticClock

module

public import J2.TwoForty.Triple.Corrected

/-! # Normalizing the four simple points and their degree-nine clock -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial Residue Cluster Opposite GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {a J : K} {L : Polynomial K}

theorem fourfold
    (g : Chart P Q 3 4 12 7 4) (t : Tie P Q 3 4 4 8 3)
    (u : Cut 3 4 12 7 4 8 3 4 13) (s : Split P Q H 3 4 4 8 3)
    (hz : (col H).rootMultiplicity 0 = 1)
    (ho : Orbits (unitLeading (col H)) L 3 ((col H).rootMultiplicity 0)) (hl : masses L = [1])
    (ha : a ≠ 0) (hp : (border P).coeff 12 = a^3) (hq : (border Q).coeff 16 = a^4)
    (hj : J ≠ 0) (he : localJac 36 48 P Q = MvPolynomial.C J*x K^77) :
    ∃ f, Fourfold (focus 8 3 12 P) (focus 8 3 16 Q) f (3*J) := by
  obtain ⟨S,hS,_⟩ := g.clock t u s
  have hn := s.col_ne t.bp
  have hs (z : K) : (unitLeading (col H)).rootMultiplicity z ≤ 1 := by
    rw [unit_order hn]
    by_cases h : 0 < (col H).rootMultiplicity z
    · have hw := member hn ho z h
      simp [hz,hl] at hw
      omega
    omega
  obtain ⟨hm,hd,⟨p,_,h₁⟩,⟨q,_,h₂⟩⟩ := s.normalized t
  have hh : unitLeading (unitLeading (col H)) = unitLeading (col H) := by
    rw [unitLeading,hm.leadingCoeff,inv_one,map_one,mul_one]
  have ht := unit_clock hS
  obtain ⟨T,_,hd',hT⟩ := Clock.simple_bracket (m := 9) (n := 4) ht (by rw [hd];decide) hs
  rw [hd] at hd'
  have hw := hS.source
  let f := C a*unitLeading (col H)
  have hf : f ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) hm.ne_zero
  refine ⟨f,hf,by unfold f;rw [natDegree_C_mul ha,hd],?_,?_,?_,mul_ne_zero (by norm_num) hj,
    ?_,T,a*(-(3:K)/3),mul_ne_zero ha hw,by omega,?_⟩
  · rw [show f = _ from rfl,rootMultiplicity_mul hf,rootMultiplicity_C,unit_order hn,hz,zero_add]
  · exact (border_from_top hm.ne_zero hd h₁ ((t.first.initial_top t.bp).trans hp)).trans
      (by rw [hh])
  · exact (border_from_top hm.ne_zero hd h₂ ((t.second.initial_top t.bp).trans hq)).trans
      (by rw [hh])
  · simpa [focus] using inward_source t.first t.second he
  rw [theta_eq,mul_comm (C _) X] at hT
  have hu := mul_left_cancel₀ X_ne_zero hT
  unfold f
  rw [derivative_C_mul,map_mul]
  norm_num at hu ⊢
  linear_combination C a*hu

end J2.TwoForty.First

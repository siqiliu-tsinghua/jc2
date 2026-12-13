module

public import J2.Degree139
public import J2.OneForty.Double
public import J2.OneForty.Edge

/-! # The two double covers at degree 140 and the degree 143 theorem -/

@[expose] public section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem OneForty.exclude56 (h : Branch P Q H z 28 2 5 21 7 7 2 7 5 3) : False := by
  obtain ⟨U,V,_,_,_,_,hd,ha,hz,_,_,_⟩ := profile h (by decide)
  obtain ⟨t,b,hp,hq⟩ := close hd hz
  obtain ⟨α,hα,h₁,hc⟩ := hp.edge ha (by decide)
  obtain ⟨γ,hγ,h₂,ht⟩ := hq.edge ha (by decide)
  obtain ⟨j,L,hj,hl,he⟩ := source hp hq ha hd.axis.jn hd.axis.equation
  refine Quintic.impossible (h₁.C_mul α) (h₂.C_mul γ) hc ht ?_
    (mul_ne_zero hα (mul_ne_zero hγ hj)) hl ?_
  · rw [← vertical_C,coeffX_vertical_mul]
    exact (Polynomial.natDegree_C_mul_le _ _).trans hp.next
  · rw [jac_C_mul_left,jac_C_mul_right,he,map_mul,map_mul,mul_assoc,mul_assoc]

theorem Sieve.to143 : Sieve.supportCases 140 143 =
    [⟨28,3,5,21,7,7,2,7,5,2⟩,⟨28,2,5,21,7,7,2,7,5,3⟩] := by decide +kernel

theorem MinBad.one_hundred_forty_four_le (h : MinBad P Q) : 144 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨U,V,H,_,z,_,_,_,_,A,b,r,s,M,B,u,v,D,c,k,_,_,_,hb,_,_,_,_,_,hm,_⟩ :=
    h.support_candidate h.one_hundred_forty_le (show Q.totalDegree ≤ 143 by omega)
  generalize A+b = g at hb hm
  rw [Sieve.to143] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with he|he <;> cases he
  · exact OneForty.exclude84 hb
  · exact OneForty.exclude56 hb

theorem jc2_le_143 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 143 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 144 ≤ 143 by decide) (h.one_hundred_forty_four_le.trans hd)

end J2

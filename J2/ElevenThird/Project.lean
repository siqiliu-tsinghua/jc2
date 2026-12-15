module

public import J2.ElevenThird.Independent
public import J2.Good.Family

/-! # Projective reduction of the primitive and the two free coefficients -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


theorem Reduced.scale (h : Reduced I) (u : K) : Reduced (C u*I) := by
  obtain ⟨hx,hd,h₂,h₄⟩ := h
  exact ⟨dvd_mul_of_dvd_right hx _,scalar_le _ hd,by rw [coeff_C_mul,h₂,mul_zero],
    by rw [coeff_C_mul,h₄,mul_zero]⟩

theorem output_scale (A B I : K[X]) (a b u : K) :
    output A B (C u*I) (u*a) (u*b) = C u*output A B I a b := by
  rw [output,output,transportSum,transportSum,theta_scale,map_mul,map_mul]
  ring

variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

theorem Reduced.reduce {I' : Polynomial (ResidueField O)} (h : Reduced I) (hi : RedPoly O I I') :
    Reduced I' := by
  obtain ⟨hx,hd,h₂,h₄⟩ := h
  exact ⟨((RedPoly.var O).pow 2).dvd hi (monic_X_pow 2) hx,hi.degree hd,
    (hi.coeff _).of_eq_zero h₂,(hi.coeff _).of_eq_zero h₄⟩

theorem output_reduce {A' B' I' : Polynomial (ResidueField O)} {a' b' : ResidueField O}
    (hA : RedPoly O A A') (hB : RedPoly O B B') (hI : RedPoly O I I')
    (ha : Red O a a') (hb : Red O b b') :
    RedPoly O (output A B I a b) (output A' B' I' a' b') := by
  have hx := RedPoly.var O
  exact ((hx.pow 3).mul (hA.pow 2)).mul (((hA.theta hI 5 3).add
    (ha.const.mul (((hx.pow 29).mul hA).mul hB))).add (hb.const.mul (hx.pow 32)))

theorem normalize [IsAlgClosed K] (O : ValuationSubring K) (I : K[X]) (a b : K) :
    ∃ (v : K) (v' : ResidueField O) (I' : Polynomial (ResidueField O)) (a' b' : ResidueField O),
      Red O v v' ∧ RedPoly O (C v*I) I' ∧ Red O (v*a) a' ∧ Red O (v*b) b' ∧
      (v' = 0 → I' = 0 → a' = 0 → b' = 0 → False) := by
  let q : Fin 4 → K[X] := ![C 1,I,C a,C b]
  obtain ⟨v,y,_,h,i,hi⟩ := weighted_family O q (fun _ => 1) (by intro; decide)
    ⟨0,show C (1:K) ≠ 0 by simp⟩
  have h₀ : RedPoly O (C (v^1)*C 1) (y 0) := h 0
  have h₁ : RedPoly O (C (v^1)*I) (y 1) := h 1
  have h₂ : RedPoly O (C (v^1)*C a) (y 2) := h 2
  have h₃ : RedPoly O (C (v^1)*C b) (y 3) := h 3
  rw [pow_one,← map_mul,mul_one] at h₀
  rw [pow_one] at h₁
  rw [pow_one,← map_mul] at h₂ h₃
  obtain ⟨hv,he⟩ := h₀.of_const
  obtain ⟨ha,hf⟩ := h₂.of_const
  obtain ⟨hb,hg⟩ := h₃.of_const
  refine ⟨v,_,_,_,_,hv,h₁,ha,hb,?_⟩
  intro h₀ h₁ h₂ h₃
  rw [h₀,map_zero] at he
  rw [h₂,map_zero] at hf
  rw [h₃,map_zero] at hg
  fin_cases i <;> contradiction

theorem Source.reduce [IsAlgClosed K] [CharP (ResidueField O) 29]
    {A' B' T' : Polynomial (ResidueField O)} (h : Source A B T)
    (hA : RedPoly O A A') (hB : RedPoly O B B') (hT : RedPoly O T T')
    (ha : A'.natDegree = 12) (hb : B'.natDegree = 20) : Source A' B' T' := by
  obtain ⟨I,a,b,hr,ht⟩ := h
  obtain ⟨v,u,I',a',b',hu,hi,he,hf,h₀⟩ := normalize O I a b
  have hm := (hr.scale v).reduce hi
  have hh := (hu.const.mul hT).add (output_reduce hA hB hi he hf)
  rw [output_scale,← mul_add] at hh
  have hd := hh.degree (scalar_le v ht)
  have hn : u ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul,zero_add] at hd
    obtain ⟨h₁,h₂,h₃⟩ := independent ha hb hm (hd.trans (by decide))
    exact h₀ hz h₁ h₂ h₃
  refine ⟨_,u⁻¹*a',u⁻¹*b',hm.scale u⁻¹,?_⟩
  have hz := scalar_le u⁻¹ hd
  rw [mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at hz
  rw [output_scale]
  exact hz

theorem Reduced.sub (h : Reduced I) (g : Reduced L) : Reduced (I-L) := by
  obtain ⟨hi,hd,h₂,h₄⟩ := h
  obtain ⟨hj,he,h₂',h₄'⟩ := g
  exact ⟨dvd_sub hi hj,diff_le hd he,by rw [coeff_sub,h₂,h₂',sub_zero],
    by rw [coeff_sub,h₄,h₄',sub_zero]⟩

theorem Source.impossible [CharP K 29] (h : Source A B T) (ha : A.natDegree = 12)
    (hb : B.natDegree = 20) (hi : Reduced I)
    (ht : (T+column A I).natDegree ≤ 40) (hu : (T+column A I).coeff 40 ≠ 0) : False := by
  obtain ⟨L,a,b,hr,hd⟩ := h
  have hh := diff_le (hd.trans (by decide : 30 ≤ 40)) ht
  rw [show T+output A B L a b - (T+column A I) = output A B (L-I) a b by
    rw [output,output,transportSum,transportSum,column,theta_sub]; ring] at hh
  obtain ⟨hl,rfl,rfl⟩ := independent ha hb (hr.sub hi) hh
  have := sub_eq_zero.mp hl
  rw [this,output,transportSum,map_zero,zero_mul,zero_mul,add_zero,add_zero] at hd
  exact hu (coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide)))

end J2.ElevenThird

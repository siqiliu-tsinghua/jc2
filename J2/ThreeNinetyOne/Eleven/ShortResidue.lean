module

public import J2.ThreeNinetyOne.Eleven.ShortScale
public import J2.Good.Primitive
import J2.Integral364.Lift

/-! # Lifting one residual position and comparing its integral remainder -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}

variable {T : ResidueField O} {r₁ s₁ : K[X]}

namespace Local
variable [IsAlgClosed K]

/-- Lift the full multiplicity of a specified residual root, without any
monicity assumption on the original polynomial. -/
theorem isolate (hf : RedPoly O f F) (hF : F ≠ 0) (he : F = (X-C T)^n*H) :
    ∃ r t : K[X], f = r*t ∧ r.Monic ∧ r.natDegree = n ∧
      RedPoly O r ((X-C T)^n) ∧ RedPoly O t H := by
  induction n generalizing f F with
  | zero =>
    rw [pow_zero,one_mul] at he
    subst F
    exact ⟨1,f,(one_mul _).symm,monic_one,natDegree_one,by rw [pow_zero]; exact RedPoly.one O,hf⟩
  | succ n ih =>
    have hr : F.IsRoot T := by rw [IsRoot.def,he]; simp
    obtain ⟨x,hx,hq⟩ := Integral364.lift hf hF hr
    obtain ⟨s,hs⟩ := dvd_iff_isRoot.mpr hq
    obtain ⟨G,hG,hg⟩ := ((RedPoly.var O).sub hx.const).cancel (X_sub_C_ne_zero _) hf hs
    have ht : G ≠ 0 := by intro hc; rw [hc,mul_zero] at hg; contradiction
    rw [pow_succ',mul_assoc, hg] at he
    obtain ⟨r,t,he',hm,hd,hu,hv⟩ := ih hG ht (mul_left_cancel₀ (X_sub_C_ne_zero T) he)
    refine ⟨(X-C x)*r,t,by rw [hs,he',mul_assoc],(monic_X_sub_C _).mul hm,?_,?_,hv⟩
    · rw [(monic_X_sub_C x).natDegree_mul hm,natDegree_X_sub_C,hd,add_comm]
    rw [pow_succ']
    exact ((RedPoly.var O).sub hx.const).mul hu

/-- A primitive modulus preserves an integral remainder on dividing by
a factor which is invertible in the residue quotient. -/
theorem integral (hf : RedPoly O f F) (hg : RedPoly O g G) (hh : RedPoly O h H)
    (hc : IsCoprime F G) (hn : F ≠ 0) (hd : r.natDegree < F.natDegree)
    (he : f ∣ r*g-h) : ∃ P, RedPoly O r P ∧ F ∣ P*G-H := by
  obtain ⟨a,A,P,Q,_,ha,hp,hq,hv⟩ := weighted_pair O (one_ne_zero : (1:K) ≠ 0) r 0
  rw [mul_one] at ha
  have ht : F ∣ P*G-C A*H := by
    apply hf.dvd_of_ne ((hp.mul hg).sub (ha.const.mul hh)) hn
    rw [mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right he _
  have hA : A ≠ 0 := by
    intro hu
    rw [hu,map_zero,zero_mul,sub_zero] at ht
    have hP : P = 0 := by
      by_contra hne
      have hm := natDegree_le_of_dvd (hc.dvd_of_dvd_mul_right ht) hne
      exact (not_lt_of_ge hm) ((hp.degree (natDegree_C_mul_le ..)).trans_lt hd)
    have hQ : Q = 0 := by simpa using hq.eq (Red.zero O).const (by simp)
    exact hv.elim (fun t => t hu) (Or.rec (fun t => t hP) (fun t => t hQ))
  have hr := (ha.inv hA).const.mul hp
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (ha.ne hA),map_one,one_mul] at hr
  exact ⟨_,hr,hf.dvd_of_ne ((hr.mul hg).sub hh) hn he⟩

end Local

end Short

end J2.ThreeNinetyOne.Eleven

module

public import J2.Fourteen392.Block
public import J2.Fourteen392.Trial10
public import J2.Fourteen392.Trial11
public import J2.Fourteen392.Trial12
public import J2.Fourteen392.Trial13
public import J2.Fourteen392.Trial30
public import J2.Fourteen392.Trial31
public import J2.Fourteen392.Trial32
public import J2.Fourteen392.Trial33

/-! # 排除两种双四重位置 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

open ClockReduction

theorem all_trials (big : Bool) (i : ℕ) (hi : i < 4) :
    ∃ (D : Chart) (T : Trial), D.big = big ∧ D.i = i ∧ D.test = true ∧ T.test D = true := by
  cases big <;> interval_cases i
  · exact ⟨chart10,trial10,rfl,rfl,chart10_test,trial10_test⟩
  · exact ⟨chart11,trial11,rfl,rfl,chart11_test,trial11_test⟩
  · exact ⟨chart12,trial12,rfl,rfl,chart12_test,trial12_test⟩
  · exact ⟨chart13,trial13,rfl,rfl,chart13_test,trial13_test⟩
  · exact ⟨chart30,trial30,rfl,rfl,chart30_test,trial30_test⟩
  · exact ⟨chart31,trial31,rfl,rfl,chart31_test,trial31_test⟩
  · exact ⟨chart32,trial32,rfl,rfl,chart32_test,trial32_test⟩
  · exact ⟨chart33,trial33,rfl,rfl,chart33_test,trial33_test⟩

variable [CharP K 29] [IsAlgClosed K] {p : Shape K} {big : Bool}
    {J b z w η j d t : K} {g k M : Row K} {S : K[X]}

theorem trial_contra (hb : monicVal b (locus big) = 0) (hp : site big b = p)
    (hc : p.c ≠ 0) (hm : Amps big p J M)
    (ha : Joined (C p.c⁻¹*p.poly) S (p.c⁻¹*p.total) η z w J j d t g k M)
    (hn : t ≠ 0 ∨ d ≠ 0 ∨ S ≠ 0) : False := by
  have hl := ha.left.root
  have hj := constantJ_eq ha.left.last
  have hj' := constantJ_eq ha.right.last
  have hJ : J ≠ 0 := by
    intro h
    apply angleJ_ne hl
    rw [← ha.left.last,h,mul_zero]
  obtain ⟨i,hi,hw⟩ := rotation hl ha.right.root
  obtain ⟨D,T,rfl,rfl,hd,ht⟩ := all_trials big i hi
  have hs : key D.big D.i b z = (η*(b+z))^9 := by
    rw [key,hp,← hj,← hw,← hj',div_eq_iff (mul_ne_zero (pow_ne_zero 7 hc) hJ)]
    have he := ha.scale
    rw [mul_pow,inv_pow] at he
    have hk : η^9*J*p.c^7 = p.total^7*j := by
      rw [he]
      field_simp
    rw [mul_pow,← hk]
    ring
  obtain ⟨hf,hu,hv⟩ := Chart.cover hd hb (quartic_zero hl)
  rw [hs] at hf hu hv
  exact Trial.eliminate ht hf hu hv rfl hp hw hj ha hn hm

theorem chord_false {ι : Type*} {V : Finset ι} {Y R : ι → K}
    (hc : Chord V Y R J) (h : Positions 1 5 (sites V Y) ∨ Positions 3 8 (sites V Y)) : False := by
  obtain ⟨big,b,hb,he,hd⟩ := positions h
  rw [sites_degree] at hd
  have hm : Amps big (site big b) J (notes V Y R) := by
    cases big
    · exact amps_one hc hd he
    · exact amps_three hc hd he
  have hz : (site big b).c ≠ 0 := by
    rw [← Shape.at_zero,← he]
    exact h.elim (fun h => h.first) (fun h => h.first)
  obtain ⟨S,η,z,w,j,d,t,g,k,_,hn,ha⟩ := hc.joint.exists_joint
  rw [unitPart,he,Shape.at_zero,eval_mul,eval_C,Shape.at_one] at ha
  exact trial_contra hb rfl hz hm ha hn

end J2.Fourteen392.Place

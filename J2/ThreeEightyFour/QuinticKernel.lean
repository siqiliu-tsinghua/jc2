module

public import J2.ThreeEightyFour.QuinticAction

/-! # Each coefficient equation is in the verified kernel of the linear action -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Check.Box

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

namespace Linear
open Fit
variable [CharP K 43]

theorem row_zero (h : Profile f G t u) (l : Layer n f G t u p q r s)
    (ha : f.coeff 3 = 1) (j : ℕ) : Acts f (vec p q r s) (row n j) 0 := by
  obtain ⟨hp,hq,hr,hs⟩ := segments l
  have hf := fun z => (data h ha z).small
  have hg := fun z => (data h ha z).large
  have ht := fun z => (data h ha z).t
  have hu := fun z => (data h ha z).u
  obtain ⟨h₁,h₂⟩ := l.short h
  unfold row
  split
  next =>
    have hx := (action hp (left n) large hg j).add (action hq (right n) small hf j)
    rw [weighted_jac,l.jac,coeff_zero] at hx
    exact hx
  split
  next =>
    split
    next he =>
      have hx := (action hp (fun _ _ => 1) t1 ht (j-34)).add
        (action hr (fun _ _ => -5) small hf (j-34))
      have he' := h₁.coeff he
      rw [mul_assoc,show (5:K[X]) = ↑(5:ℕ) by norm_num,coeff_natCast_mul,Nat.cast_ofNat] at he'
      rw [weighted_const,weighted_const,he',Int.cast_one,Int.cast_neg,Int.cast_ofNat,one_mul,
        neg_mul,add_neg_cancel] at hx
      exact hx
    next => exact Acts.zero _ _
  split
  next =>
    split
    next he =>
      have hx := (action hp (fun _ _ => 2) u1 hu (j-43)).add
        (action hs (fun _ _ => -5) small hf (j-43))
      have he' := h₂.coeff he
      rw [mul_assoc,mul_assoc,show (5:K[X]) = ↑(5:ℕ) by norm_num,
        show (2:K[X]) = ↑(2:ℕ) by norm_num,coeff_natCast_mul,coeff_natCast_mul,
        Nat.cast_ofNat,Nat.cast_ofNat] at he'
      rw [weighted_const,weighted_const,Int.cast_ofNat,Int.cast_neg,Int.cast_ofNat,
        he',neg_mul,add_neg_cancel] at hx
      exact hx
    next => exact Acts.zero _ _
  split
  next => exact Acts.zero _ _
  next he =>
    obtain ⟨hl,hz⟩ := blocked l (Bool.eq_false_iff.mpr he)
    rw [← hz]
    exact Acts.slot _ _ hl

theorem combined (h : Profile f G t u) (l : Layer n f G t u p q r s)
    (ha : f.coeff 3 = 1) (w : Mix) : Acts f (vec p q r s) (combine n w) 0 := by
  induction w with
  | nil => exact Acts.zero _ _
  | cons v w ih =>
    obtain ⟨j,x⟩ := v
    have hx := (row_zero h l ha j).scale (x := digits x)
      (b := Code.digits (third f 2) 128 x) (fun z => digits_eval _ _)
    rw [mul_zero] at hx
    simpa only [add_zero,combine] using hx.add ih

theorem injective [Infinite K] (h : Profile f G t u) (l : Layer n f G t u p q r s)
    (ha : f.coeff 3 = 1)
    (hi : ∀ i : Fin 46, ∃ w v, check n i.val w v = true) : False := by
  apply nontrivial l
  intro i he
  obtain ⟨w,v,ht⟩ := hi ⟨i,he⟩
  have ha' := combined h l ha w
  have hs : Acts f (vec p q r s) (marker i) 0 := by
    obtain ⟨L,hL,hv⟩ := ha'
    refine ⟨L,fun z => ?_,hv⟩
    have hx := Form.verified (env f z) (by decide) (by decide) ht
    rw [Form.eval_sub,Form.eval_sub,Form.eval_mul,(data h ha z).root,zero_mul,sub_zero,
      sub_eq_zero] at hx
    exact hx.symm.trans (hL z)
  obtain ⟨L,hL,hv⟩ := hs
  obtain ⟨M,hM,hw⟩ := Acts.slot f (vec p q r s) he
  have hm : M = L := Polynomial.funext fun z => (hM z).symm.trans (hL z)
  rw [← hw,hm,hv]

end Linear

end J2.ThreeEightyFour.Quintic

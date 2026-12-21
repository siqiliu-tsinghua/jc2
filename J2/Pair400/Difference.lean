module

public import J2.Pair400.Data

/-! # 由首修正之差恢复一阶变分的低次项 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open GD

structure Line (k l : K[X]) : Prop where
  origin : l.coeff 0 = 0
  first : ∃ w u v : K, (w ≠ 0 ∨ u ≠ 0) ∧ Agree 10 (signal w u l) (signal 0 v k)

structure Short (r s N : ℕ) (t : K) (l : K[X]) : Prop where
  bound : N ≤ 7
  witness : ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ N ∧ Agree 31 (family r s t*l) p

theorem Short.low (h : Short r s N t l) (he : Agree 9 l 0) : False := by
  obtain ⟨p,hn,hd,hp⟩ := h.witness
  have hh := (hp.symm.lower (by decide : 9 ≤ 31)).trans ((Agree.refl _).mul he)
  rw [mul_zero] at hh
  exact hn (short_equal hh (by have := h.bound; omega) (by simp))

variable [CharP K 31]

theorem step_ne (hi : i < 9) : (20:K)-i ≠ 0 ∧ 1-5*((i:K)+1) ≠ 0 := by
  have hm : (20:K)-i ≠ 0 := by
    have hn := small_ne (K := K) (20-i) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)] at hn
    exact_mod_cast hn
  refine ⟨hm,fun he => hm ?_⟩
  have hf := step_identity (K := K) i hi
  rw [he,zero_mul] at hf
  linear_combination hf

theorem infinite (hk : k.coeff 0 = 1) (hl : l.coeff 0 = 0) (hu : u ≠ 0)
    (he : Agree 10 (signal 0 u l) (signal 0 v k)) : Agree 9 l 0 := by
  have hh := he.coeff (by decide : 0+1 < 10)
  rw [signal,signal,beam_succ,beam_succ,hk,hl] at hh
  have hv : v = 0 := by
    apply mul_right_cancel₀ (step_ne (K := K) (by decide : 0 < 9)).1
    linear_combination -hh
  subst v
  refine Agree.of_coeff fun i hi => ?_
  have h := he.coeff (by omega : i+1 < 10)
  rw [signal,signal,beam_succ,beam_succ] at h
  rw [coeff_zero]
  apply mul_left_cancel₀ (mul_ne_zero hu (step_ne hi).1)
  linear_combination h

theorem recovery (hl : l.coeff 0 = 0) (hw : w ≠ 0)
    (he : Agree 10 (signal w u l) (signal 0 v k)) (hi : i < 10) :
    l.coeff i = -(v/w)*change k (u/w) i := by
  induction i with
  | zero => rw [hl,change,mul_zero]
  | succ i ih =>
    have hs := step_identity (K := K) i (by omega)
    have hh := he.coeff hi
    rw [signal,signal,beam_succ,beam_succ,ih (by omega)] at hh
    rw [change]
    apply mul_left_cancel₀ (mul_ne_zero hw (step_ne (by omega : i < 9)).2)
    field_simp at hh ⊢
    linear_combination hh + v*(w*k.coeff i+u*change k (u/w) i)*hs

theorem Line.test (h : Line (family m n t) l) (hs : Short r s N t l) :
    ∃ u, TailTest m n r s N t u := by
  obtain ⟨w,u,v,hw,he⟩ := h.first
  have hn : w ≠ 0 := by
    rintro rfl
    exact hs.low (infinite (bin_unit m n 1 t) h.origin (hw.resolve_left (by simp)) he)
  have hr (i : ℕ) (hi : i < 10) := recovery h.origin hn he hi
  have hv : -(v/w) ≠ 0 := by
    intro hx
    apply hs.low
    refine Agree.of_coeff fun i hi => ?_
    rw [hr i (by omega),hx,zero_mul,coeff_zero]
  obtain ⟨p,_,hp,hw'⟩ := hs.witness
  refine ⟨u/w,fun i hi hj => ?_⟩
  have hf := hw'.coeff (show i < 31 by omega)
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi),mul_row] at hf
  apply mul_left_cancel₀ hv
  rw [mul_zero,tailTerm,Finset.mul_sum,← hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hr (i-j) (by omega)]
  ring

theorem Line.ten (h : Line (family 24 1 t) l) (hs : Short 10 2 6 t l)
    (ht : t = 0 ∨ tenTest t = 0) : False := by
  obtain ⟨_,hh⟩ := h.test hs
  refine hh.impossible ?_ checkTen
  norm_num [atParam,polyTen,Finset.sum_range_succ]
  rcases ht with h₀|h₀
  · simp [h₀]
  unfold tenTest at h₀
  linear_combination t*h₀

theorem Line.two (h : Line (family 11 1 t) l) (hs : Short 22 2 6 t l)
    (ht : t = 1 ∨ twoTest t = 0) : False := by
  obtain ⟨_,hh⟩ := h.test hs
  refine hh.impossible ?_ checkTwo
  norm_num [atParam,polyTwo,Finset.sum_range_succ]
  have hp : (31:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 31
  have he : (t-1)*twoTest t = 0 := mul_eq_zero.mpr (ht.imp_left sub_eq_zero.mpr)
  unfold twoTest at he
  linear_combination he + (1+t+t^3+t^4)*hp

theorem Line.mixed (h : Line (family 24 11 t) l) (hs : Short 10 22 6 t l)
    (ht : cubic 1 t = 0) : False := by
  obtain ⟨_,hh⟩ := h.test hs
  refine hh.impossible ?_ checkMixed
  norm_num [atParam,polyMixed,Finset.sum_range_succ]
  unfold cubic at ht
  linear_combination ht

theorem Line.joint (h : Line (family 24 1 1) l) (hs : Short 11 2 7 1 l) : False := by
  obtain ⟨_,hh⟩ := h.test hs
  refine hh.impossible ?_ checkJoint
  norm_num [atParam,polyJoint,Finset.sum_range_succ]
  exact_mod_cast CharP.cast_eq_zero K 31

theorem Line.single (h : Line (family 11 1 0) l) (hs : Short 22 2 7 0 l) : False := by
  obtain ⟨_,hh⟩ := h.test hs
  exact hh.impossible (by norm_num [atParam,polySingle,Finset.sum_range_succ]) checkSingle

end J2.Pair400

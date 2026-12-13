module

public import J2.TwoSeven.Pole
public import J2.OneNinetyTwo.Table
public import J2.Twin.Input

/-! # The same crossing occurs at both finite centers -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Polynomial Residue Sieve Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H T R : Plane K} {A : Polynomial K} {z t : K}

theorem classify (h : Horizontal P Q T 2 3 56 8) (ht : (row T).rootMultiplicity t = 28) :
    masses (row T) = [28,28] ∧
    ∃ H z, Branch (translateX t P) (translateX t Q) H z 64 2 3 28 8 4 1 4 3 7 := by
  obtain ⟨H,z,M,B,u,v,D,c,k,path,g,he,hm⟩ := h.routed (t := t) (by omega)
    (lo := 192) (hi := 195) (by decide) (by decide)
  rw [to195] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false,track,Track.mk.injEq,Candidate.mk.injEq,
    Case.mk.injEq,Sieve.Edge.mk.injEq,true_and,Nat.reduceEqDiff,false_and,and_false,or_false,false_or] at hm
  rcases hm with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,_,hl⟩ | ⟨_,hx,_⟩
  · exact ⟨hl,H,z,g.toBranch⟩
  · rw [hx,ht] at he
    contradiction

structure Both (P Q T : Plane K) (t : K) : Prop where
  h : Horizontal P Q T 2 3 56 8
  nz : t ≠ 0
  shape : ∃ a : K, a ≠ 0 ∧ row T = C a * (X^28*(X-C t)^28)
  other : ∃ H z, Branch (translateX t P) (translateX t Q) H z 64 2 3 28 8 4 1 4 3 7

theorem both (h : Horizontal P Q T 2 3 56 8) (hc : Centered P Q 2 3 56 8 28) :
    ∃ t, Both P Q T t := by
  classical
  have hb := h.bottom 0
  simp only [translateX,map_zero,add_zero,subst_id] at hb
  have h₀ : (row T).rootMultiplicity 0 = 28 := by have := hb.unique hc.lower; omega
  have hl := (classify h h₀).1
  have ho (β : K) : 28 ∣ (row T).rootMultiplicity β := by
    rcases Nat.eq_zero_or_pos ((row T).rootMultiplicity β) with hz|hp
    · rw [hz]; exact dvd_zero _
    have hm := (masses_mem (row T)).mpr ⟨β,(GD.root_mem h.ne).mpr hp,rfl⟩
    simp [hl] at hm
    rw [hm]
  obtain ⟨a,t,ha,ht,he⟩ := Twin.two_equal (by decide : 0 < 28) h.ne h.degree h₀ ho
  have ht' : (row T).rootMultiplicity t = 28 := by
    rw [he,rootMultiplicity_mul (he ▸ h.ne),rootMultiplicity_C,zero_add,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
        (pow_ne_zero _ (X_sub_C_ne_zero _))),rootMultiplicity_eq_zero (by simp [IsRoot,ht]),
      zero_add,order_pow (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C,ite_eq_left rfl,Nat.mul_one]
  exact ⟨t,h,ht,⟨a,ha,he⟩,(classify h ht').2⟩

omit [IsAlgClosed K] [CharZero K] in
theorem Both.top (g : Both P Q T t) :
    slice P 16 ≠ 0 ∧ (slice P 16).natDegree = 112 ∧
    ∀ z : K, (slice P 16).rootMultiplicity z = 2*(row T).rootMultiplicity z := by
  have h := g.h
  obtain ⟨α,_,ha,_,he,_⟩ := h.powers
  have hs : slice P 16 = C α*(row T)^2 := by
    change row (stripe P (2*8)) = _
    rw [he,map_mul,row_C,map_pow]
  have hn := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 h.ne)
  rw [hs]
  exact ⟨hn,by rw [natDegree_mul (C_ne_zero.mpr ha) (pow_ne_zero 2 h.ne),natDegree_C,
    natDegree_pow,h.degree],fun z => by rw [rootMultiplicity_mul hn,
      rootMultiplicity_C,order_pow h.ne,zero_add]⟩

theorem Both.poles (g : Both P Q T t) (h : Branch P Q H z 64 2 3 28 8 4 1 4 3 7)
    (hr : Fraction P Q 16 A R) (ha : A ≠ 0) :
    slice R 15 ≠ 0 ∧ (slice R 15).natDegree + 7 = (A*slice P 16).natDegree := by
  classical
  have hp : Top (axis 1) P 16 := g.h.minimal.horizontal g.h.left
  obtain ⟨hs,hd,ho⟩ := g.top
  have hn := mul_ne_zero ha hs
  have he := at_seven h hp hr
  obtain ⟨hw,h₀⟩ := he.bound hn
  have hb : Bound (dir 1 1) P 128 := by
    intro i hi
    have hh := degree_mem hi
    rw [degree_pair,h.degrees.left] at hh
    rw [wt_dir,mul_one,mul_one]
    omega
  have hu := hr.infinity hp.bound (by decide) ha hs hw h.minimal.keller (b := 1)
    (by rw [hd]; exact hb) (k := 7) (by decide) (by rw [hd])
  refine ⟨hw,hu.antisymm ?_⟩
  by_contra! hlt
  change (slice R 15).natDegree + 7 < _ at hlt
  have h₁ := pow_ne_zero 4 (X_ne_zero (R := K))
  have h₂ := pow_ne_zero 4 (X_sub_C_ne_zero t)
  suffices hm : ∀ x : K, (A*slice P 16).rootMultiplicity x ≤
      (slice R 15).rootMultiplicity x + (X^4*(X-C t)^4).rootMultiplicity x by
    obtain ⟨k,hk⟩ := Residue.denominator hn hw (mul_ne_zero h₁ h₂)
      (by rw [natDegree_mul h₁ h₂,natDegree_X_pow,natDegree_pow,natDegree_X_sub_C]; omega) hm
    exact he.strict hn t k g.nz hk
  intro x
  rw [rootMultiplicity_mul (mul_ne_zero h₁ h₂),order_pow (X_sub_C_ne_zero t),rootMultiplicity_X_sub_C]
  by_cases hx : x = 0
  · rw [hx,show ((X:Polynomial K)^4).rootMultiplicity 0 = 4 by rw [row_order_zero,natTrailingDegree_X_pow]]
    omega
  by_cases ht : x = t
  · obtain ⟨H',z',h'⟩ := g.other
    have he' := at_seven h' ((g.h.translate t).minimal.horizontal (g.h.translate t).left)
      (hr.translate t)
    rw [slice_translateX,slice_translateX,← mul_comp] at he'
    have hv := (he'.bound (mt comp_X_add_C_eq_zero_iff.mp hn)).2
    rw [order_comp hn (by simp),order_comp hw (by simp),eval_add,eval_X,eval_C,zero_add] at hv
    rw [ht,ite_eq_left rfl]
    omega
  obtain ⟨a,ha,hr'⟩ := g.shape
  have hw' : (row T).rootMultiplicity x = 0 :=
    rootMultiplicity_eq_zero (by
      simp [hr',IsRoot,hx,ha,sub_ne_zero.mpr ht])
  obtain ⟨_,_,hj⟩ := h.minimal.keller
  rw [rootMultiplicity_mul hn]
  exact (hr.finite hp.bound hj hs hw (by rw [ho,hw']; decide)).trans (Nat.le_add_right _ _)

end J2.TwoSeven

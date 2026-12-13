module

public import J2.OneEightyNine.Table
public import J2.OneEightyNine.Local
public import J2.OneFifty.Endgame

/-! # All finite places of the degree 189 row -/

@[expose] public section
noncomputable section
namespace J2.OneEightyNine
open Polynomial Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q T R : Plane K} {A : Polynomial K} {t : K}

theorem classify (h : Horizontal P Q T 2 3 54 9) (ht : 9 < (row T).rootMultiplicity t) :
    (row T).rootMultiplicity t = 24 ∧
    ∃ H z, Branch (translateX t P) (translateX t Q) H z 63 2 3 24 9 3 1 3 2 8 := by
  obtain ⟨H,z,M,B,u,v,D,c,k,path,g,he,hm⟩ := h.routed ht (lo := 189) (hi := 191)
    (by decide) (by decide)
  rw [to191,List.mem_singleton] at hm
  simp only [track,Track.mk.injEq,Candidate.mk.injEq,Case.mk.injEq,Sieve.Edge.mk.injEq,
    true_and] at hm
  rcases hm with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,_⟩
  exact ⟨he.symm,H,z,g.toBranch⟩

theorem second (h : Horizontal P Q T 2 3 54 9) (hc : Centered P Q 2 3 54 9 24) :
    ∃ t : K, t ≠ 0 ∧ ∀ z : K, z ≠ 0 → 9 < (row T).rootMultiplicity z → z = t := by
  have hb := h.bottom 0
  simp only [translateX,map_zero,add_zero,subst_id] at hb
  have h₀ := hb.unique hc.lower
  by_cases hn : ∃ t : K, t ≠ 0 ∧ 9 < (row T).rootMultiplicity t
  · obtain ⟨t,ht,h₁⟩ := hn
    refine ⟨t,ht,fun z hz h₂ => ?_⟩
    by_contra hne
    have hh := three_orders h.ne hz hne ht.symm
    rw [(classify h h₂).1,(classify h h₁).1,h.degree] at hh
    omega
  exact ⟨1,one_ne_zero,fun z hz hh => (hn ⟨z,hz,hh⟩).elim⟩

omit [IsAlgClosed K] [CharZero K] in
theorem top_row (h : Horizontal P Q T 2 3 54 9) :
    slice P 18 ≠ 0 ∧ (slice P 18).natDegree = 108 ∧
      ∀ z : K, (slice P 18).rootMultiplicity z = 2*(row T).rootMultiplicity z := by
  obtain ⟨α,_,ha,_,he,_⟩ := h.powers
  have hs : slice P 18 = C α*(row T)^2 := by
    change row (stripe P (2*9)) = _
    rw [he,map_mul,row_C,map_pow]
  have hn := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 h.ne)
  rw [hs]
  exact ⟨hn,by rw [natDegree_mul (C_ne_zero.mpr ha) (pow_ne_zero 2 h.ne),natDegree_C,
    natDegree_pow,h.degree],fun z => by rw [rootMultiplicity_mul hn,
      rootMultiplicity_C,order_pow h.ne,zero_add]⟩

theorem poles (h : Horizontal P Q T 2 3 54 9) (hc : Centered P Q 2 3 54 9 24)
    (hr : Fraction P Q 18 A R) (ha : A ≠ 0) (hn : slice R 17 ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ ∀ z : K, (A*slice P 18).rootMultiplicity z ≤
      (slice R 17).rootMultiplicity z+(X^3*(X-C t)^3).rootMultiplicity z := by
  obtain ⟨t,ht,h₂⟩ := second h hc
  obtain ⟨hp,_,ho⟩ := top_row h
  obtain ⟨J,_,hj⟩ := h.minimal.keller
  have hh : Top (axis 1) P 18 := h.minimal.horizontal h.left
  refine ⟨t,ht,fun z => ?_⟩
  have hd := mul_ne_zero ha hp
  by_cases hz : 9 < (row T).rootMultiplicity z
  · obtain ⟨_,H,u,g⟩ := classify h hz
    have h₀ := h.translate z
    have ht' := at_eight g (h₀.minimal.horizontal h₀.left) (hr.translate z)
    rw [slice_translateX,slice_translateX,← mul_comp] at ht'
    have hd' : (A*slice P 18).comp (X+C z) ≠ 0 := mt comp_X_add_C_eq_zero_iff.mp hd
    have hx := (ht'.bound hd').2
    rw [order_comp hd (by simp),order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add] at hx
    apply hx.trans
    apply Nat.add_le_add_left
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (X_sub_C_ne_zero _))),order_pow X_ne_zero,order_pow (X_sub_C_ne_zero _)]
    by_cases he : z = 0
    · rw [he,simple_order (f := (X:Polynomial K)) (by simp) (by simp)]
      omega
    rw [h₂ z he hz,simple_order (f := X-C t) (by simp) (by simp)]
    omega
  obtain ⟨_,hS⟩ := h.clock
  have := hS.no_resonance z
  rw [rootMultiplicity_mul hd]
  exact (hr.finite hh.bound hj hp hn (by rw [ho]; omega)).trans (Nat.le_add_right _ _)

end J2.OneEightyNine

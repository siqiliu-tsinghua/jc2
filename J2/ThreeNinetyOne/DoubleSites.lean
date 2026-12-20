module

public import J2.ThreeNinetyOne.SeventhMoments
public import J2.ThreeNinetyOne.DoubleClock
public import J2.DoubleTests.Exclude
public import J2.Poles.Factors

/-! # Interpolating the two orbits of double points -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Doubles
open Polynomial Residue Poles Seventh

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f : K[X]}

open scoped Classical
open TripleDoubles

variable {x y : K} {L : K[X]} {e : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem other (hc : 3 < (group f 2).card) (x : K) :
    ∃ y ∈ group f 2, x^3 ≠ y^3 := by
  by_contra! hn
  have hm := monic_X_pow_sub_C (x^3) (by decide : (3:ℕ) ≠ 0)
  have hsub : group f 2 ⊆ (X^3-C (x^3)).roots.toFinset := by
    intro y hy
    apply (GD.root_mem hm.ne_zero).mpr
    exact (rootMultiplicity_pos hm.ne_zero).mpr (by simp [IsRoot.def,hn y hy])
  apply hc.not_ge
  refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
  exact (card_roots' _).trans (by rw [natDegree_X_pow_sub_C])

theorem shape (ho : Orbits f L 3 e) (hf : f.Monic) (hd : f.natDegree = 13)
    (h₀ : f.rootMultiplicity 0 = 1) (hc : (group f 2).card = 6)
    (hx : x ∈ group f 2) (hy : y ∈ group f 2) (hn : x^3 ≠ y^3) :
    f = X*base (x^3) (y^3)^2 ∧ nodes (group f 2) = base (x^3) (y^3) := by
  have he := ho.order_zero.symm.trans h₀
  subst e
  have hL : L.Monic := by
    have ht := hf.leadingCoeff
    rwa [ho.split,pow_one,leadingCoeff_mul,leadingCoeff_X,one_mul,leadingCoeff_expand ho.pp] at ht
  have hd' : L.natDegree = 2+2 := by have := ho.total; omega
  have order (z : K) (hz : z ∈ group f 2) : L.rootMultiplicity (z^3) = 2 := by
    rw [mem_group (by decide : 0 < 2)] at hz
    have ht : z ≠ 0 := by intro he; rw [he,h₀] at hz; contradiction
    rwa [← ho.order ht]
  have hF : f = X*base (x^3) (y^3)^2 := by
    have h := pair_roots hL hd' (order x hx) (order y hy) hn
    rw [base,ho.split,pow_one,h,map_mul,map_pow (expand K 3),map_pow (expand K 3),
      map_sub,map_sub,expand_X,expand_C,expand_C,mul_pow]
  have hm := monic_X_pow_sub_C (x^3) (by decide : (3:ℕ) ≠ 0)
  have hm' := monic_X_pow_sub_C (y^3) (by decide : (3:ℕ) ≠ 0)
  have hb : (base (x^3) (y^3)).Monic := hm.mul hm'
  refine ⟨hF,(eq_of_monic_of_dvd_of_natDegree_le (nodes_monic _) hb ?_ ?_).symm⟩
  · apply NinetyNine.Eight.dvd_orders (nodes_monic _).ne_zero
    intro z
    rw [nodes_order]
    split
    · next hz =>
        have hz' := (mem_group (by decide : 0 < 2)).mp hz
        have ht : z ≠ 0 := by intro he; rw [he,h₀] at hz'; contradiction
        have hv := (rootMultiplicity_pos hf.ne_zero).mp (by omega : 0 < f.rootMultiplicity z)
        simp [IsRoot.def,hF,ht] at hv
        exact (rootMultiplicity_pos hb.ne_zero).mpr hv
    exact Nat.zero_le _
  · rw [nodes_degree,hc,base,hm.natDegree_mul hm',natDegree_X_pow_sub_C,natDegree_X_pow_sub_C]

omit [CharZero K] [IsAlgClosed K] in
theorem derivative_base (x y : K) :
    (derivative (base (x^3) (y^3))).eval x = 3*x^2*(x^3-y^3) := by
  rw [base,derivative_mul]
  simp only [derivative_sub,derivative_C,derivative_pow,derivative_X,mul_one,sub_zero,
    eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_C]
  norm_num

omit [CharZero K] [IsAlgClosed K] in
theorem local_unit (hx : x ∈ group f 2) (hf : f = X*base (x^3) (y^3)^2)
    (hn : nodes (group f 2) = base (x^3) (y^3)) :
    J2.amplitude f 2 x = 9*x^5*(x^3-y^3)^2 := by
  rw [nodes_amplitude hx (L := X) (by rw [hn,hf,mul_comm]),hn,derivative_base,eval_X]
  ring

variable {P Q R H : Plane K} {J z : K}

theorem finish (ho : Orbits f L 3 e) (hr : DoubleTests.Roots f)
    (t : Data 5 6 13 10 13 16 P Q R f J) : False := by
  have htest : Test 5 6 13 10 13 16 2 19 3 1 256 19 5 := by constructor <;> decide +kernel
  obtain ⟨w,hw,ht⟩ := moments t htest (fun z => by have := hr.small z; omega)
  have law (z : K) (hz : z ∈ group f 2) : DoubleLaw J (J2.amplitude f 2 z) (w z) := by
    obtain ⟨A,B,h₁,h₂⟩ := ht z hz
    norm_num at h₁
    exact double h₁ t.jn h₂
  obtain ⟨x,hx⟩ := hr.pair
  have hx' := (mem_group (by decide : 0 < 2)).mpr hx
  have hu := law x hx'
  have hdeg := Small360.interp_nonzero hw hx' hu.1
  have hcard : (group f 2).card = 6 := by
    have := MomentOrder.group_bound f 2
    rw [t.degree] at this
    omega
  obtain ⟨y,hy,hn⟩ := other (by omega : 3 < (group f 2).card) x
  have hv := law y hy
  obtain ⟨hf,hN⟩ := shape ho t.monic t.degree hr.zero hcard hx' hy hn
  have hN' : nodes (group f 2) = base (y^3) (x^3) := by rw [hN,base,base,mul_comm]
  have hf' : f = X*base (y^3) (x^3)^2 := by rw [hf,base,base,mul_comm (X^3-C (x^3))]
  rw [local_unit hx' hf hN] at hu
  rw [local_unit hy hf' hN'] at hv
  have h₀ := hr.zero
  have hx₀ : x ≠ 0 := by rintro rfl; omega
  have hy₀ : y ≠ 0 := by
    have := (mem_group (by decide : 0 < 2)).mp hy
    rintro rfl
    omega
  obtain ⟨S,hS⟩ := t.clock
  apply conflict hx₀ hy₀ hn hS t.degree hf hu hv
  have hp := eq_C_of_natDegree_eq_zero (show (interp (group f 2) w 0).natDegree = 0 by omega)
  have hxv := interp_eval (w := w) hx'
  have hyv := interp_eval (w := w) hy
  rw [hp,eval_C,hN,derivative_base] at hxv
  rw [hp,eval_C,hN',derivative_base] at hyv
  apply mul_left_cancel₀ (show 3*(x^3-y^3) ≠ 0 by simp [sub_ne_zero.mpr hn])
  linear_combination hyv-hxv

theorem _root_.J2.ThreeNinetyOne.track9 (g : Routed P Q H z 5 6 52 13 52 13 13 3 13 10 2 ⟨52,13,[]⟩) :
    False := by
  obtain ⟨_,_,ho,_⟩ := g.toBranch.positions
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 16) rfl rfl
  exact finish (g.toBranch.column_positions ho)
    (DoubleTests.roots g.toBranch (by decide) (by decide +kernel)) h

end J2.ThreeNinetyOne.Doubles

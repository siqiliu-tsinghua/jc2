module

public import J2.SevenPairs.Interpolation

/-! # The five simple pairs and the cubic lift weighted at a fourfold centre -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {k D c m n i j l N : ℕ}

open Approx

open SevenPairs Opposite

structure Split (g L : K[X]) : Prop extends Orbits g L 2 4 where
  simple : masses L = [1,1,1,1,1]

namespace Split
variable (h : Split g L)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem middle : g.rootMultiplicity 0 = 4 := by
  have hn := h.full_ne
  rw [h.split] at hn ⊢
  rw [rootMultiplicity_mul hn,row_order_zero,natTrailingDegree_X_pow,
    rootMultiplicity_eq_zero (by rw [IsRoot,expand_eval,zero_pow (by decide)]; exact h.nz),add_zero]

omit [IsAlgClosed K] in
theorem outer (hn : z ≠ 0) (hz : 0 < g.rootMultiplicity z) :
    g.rootMultiplicity z = 1 := by
  rw [h.order hn] at hz ⊢
  have hh := (masses_mem L).mpr ⟨_,(GD.root_mem h.ne).mpr hz,rfl⟩
  simpa [h.simple] using hh

omit [CharZero K] [IsAlgClosed K] in
theorem zero (s : Stage P Q a g) : Chart (lower P) (upper Q) 3 4 2 5 4 := by
  simpa [center] using s.child 0 4 h.middle (by decide)

end Split

abbrev weight (b : K) := balanced 2 b
abbrev product (b : K) (U : Plane K) := (weight b)^3*U
abbrev face (a : K) (g : K[X]) := X^5*stem a g

omit [CharZero K] [IsAlgClosed K] in
theorem degree (s : Stage P Q a g) : (face a g).natDegree = 19 := by
  rw [face,natDegree_mul (pow_ne_zero _ X_ne_zero) s.sn,natDegree_X_pow,s.sd]

omit [CharZero K] [IsAlgClosed K] in
theorem weighted_bound (b : K) :
    Bound (inward ↑(1:ℕ) ↑(3:ℕ)) (weight b) (-((↑(1:ℕ):ℤ)*↑(5:ℕ))) := by
  apply ((((bound_y _ _).mul ((bound_y _ _).sub
    (((bound_x _ _).C_mul b).mono (by decide : inward 1 3 0 ≤ inward 1 3 1)))).pow 2).mul
    (bound_y _ _)).mono
  decide

omit [CharZero K] [IsAlgClosed K] in
theorem start (b : K) (c : Chart U V 3 4 2 5 4) : Starts (product b U) (3*9) := by
  have hs : Starts (weight b) 5 := by
    constructor
    · rw [weight,border_balanced]; simp
    rw [weight,border_balanced,natTrailingDegree_X_pow]
  exact (hs.pow 3).mul c.first

theorem bound (b : K) (c : Chart U V 3 4 2 5 4) :
    Bound (inward ↑(1:ℕ) ↑(3:ℕ)) (product b U) (-((↑(1:ℕ):ℤ)*↑(3*9:ℕ))) :=
  ((weighted_bound b).inward_power 3).inward_mul (TwoHundred.central_tie c).first

theorem outside (c : Chart (center z U) (center z V) 3 4 2 5 1)
    (hn : z ≠ 0) (hr : PowerRow 3 (product b U) i f) :
    2 ≤ f.rootMultiplicity z ∨ 9 ≤ 2*i+3*f.rootMultiplicity z := by
  obtain ⟨_,_,path,h',t⟩ := TwoHundred.single c
  have hw : (border (weight b^3)).eval z ≠ 0 := by
    rw [map_pow,weight,border_balanced,eval_pow,eval_pow,eval_X]
    exact pow_ne_zero _ (pow_ne_zero _ hn)
  unfold product at hr
  rw [← pow_one U] at hr
  exact hr.unit_power path hw (by decide) (by decide) (by decide) h'.first t.first t.bp

theorem inside (c : Chart U V 3 4 2 5 4) (hr : PowerRow 3 (product b U) i f) (hi : i ≤ 3) :
    18 ≤ f.rootMultiplicity 0 := by
  rw [row_order_zero]
  have hh := hr.initial_order (by decide) (by decide) (start b c) (bound b c) (by decide)
  omega

theorem cube (s : Stage P Q a g) (h : Split g L) (b : K) :
    ∃ T, border T = face a g ∧ x K^3 ∣ product b (lower P)-T^3 := by
  have hf : border (product b (lower P)) = face a g^3 := by
    rw [product,map_mul,map_pow,weight,border_balanced,s.first,face,mul_pow]
  apply lift_free (by decide) hf
  intro i E hi hr
  have hn := ne_zero_of_natDegree_gt ((degree s).trans_gt (by decide : 0 < 19))
  apply GD.dvd_of_orders (pow_ne_zero _ hn)
  intro z
  rw [order_pow hn,face,rootMultiplicity_mul hn,s.ord]
  by_cases hz : z = 0
  · subst z
    rw [h.middle,row_order_zero,natTrailingDegree_X_pow]
    exact inside (h.zero s) hr hi.le
  rw [rootMultiplicity_eq_zero (by simp [hz]),zero_add]
  by_cases hm : 0 < g.rootMultiplicity z
  · have he := h.outer hz hm
    have ht := outside (s.child z 1 he (by decide)) hz hr
    omega
  omega

end J2.FivePairs

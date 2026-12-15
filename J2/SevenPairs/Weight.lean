module

public import J2.SevenPairs.Stage
public import J2.Approx.Balanced
public import J2.Approx.PartnerOrder
public import J2.TwoHundred.Central

/-! # Lifting at the light pair and at the fourteenfold centre -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {k D c m n i j l N : ℕ}

open Approx

theorem Stage.cube (h : Stage P Q a g) (ho : Plain g) :
    ∃ T, border T = stem a g ∧ x K^3 ∣ lower P-T^3 := by
  apply lift_free (by decide) h.first
  intro u L hu hr
  apply GD.dvd_of_orders (pow_ne_zero _ h.sn)
  intro z
  rw [order_pow h.sn,h.ord]
  by_cases hz : 0 < g.rootMultiplicity z
  · have hz' := ho.simple hz
    obtain ⟨V,hv⟩ := TwoHundred.satellite (h.child z 1 hz' (by decide))
    have := hv.order hr (by decide) (by decide) (by decide)
    omega
  omega

namespace Input
variable (h : Input P Q R f J a b)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem starts (k : ℕ) : Starts ((balanced k b)^3*P) (3*(2*k+1+14)) := by
  have hs : Starts ((balanced k b)^3) (3*(2*k+1)) := by
    constructor
    · rw [map_pow,border_balanced]; simp
    rw [map_pow,border_balanced,← pow_mul,natTrailingDegree_X_pow,mul_comm]
  have hp : Starts P (3*14) := by
    refine ⟨h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero),?_⟩
    rw [← row_order_zero,h.first,order_pow h.monic.ne_zero,h.root]
  rw [mul_add 3]
  exact hs.mul hp

theorem light_order (hr : PowerRow 3 ((balanced k b)^3*P) i L) (hi : i < 12) :
    4 ≤ L.rootMultiplicity a := by
  have hp : Starts (center a P) (3*2) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,h.light])
  have hq : Starts (center a Q) 8 := row_center_starts
    (h.second.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.second,order_pow h.monic.ne_zero,h.light])
  have hw : (border ((balanced k b)^3)).eval a ≠ 0 := by
    rw [map_pow,border_balanced,eval_pow,eval_pow,eval_X]
    exact pow_ne_zero _ (pow_ne_zero _ h.sep)
  have hj : localJac 32 24 (center a Q) (center a P) = MvPolynomial.C (-J)*x K^53 := by
    rw [localJac_swap,map_neg,neg_mul]
    exact congrArg Neg.neg (h.centered a)
  have ht := hr.order_partner (a := 4) (c := 3) (E := 32) (F := 24)
    (by decide) (by decide) hw hp hq hj (neg_ne_zero.mpr h.jn) rfl rfl
    (by decide) (by decide) (by decide +kernel)
  omega

end Input

namespace Stage
variable (s : Stage P Q a g)
include s

omit [CharZero K] [IsAlgClosed K] in
theorem bound (k : ℕ) (b : K) :
    Bound (inward ↑(1:ℕ) ↑(2:ℕ)) ((balanced k b)^3*P) (-((↑(1:ℕ):ℤ)*↑(3*(2*k+1+14):ℕ))) := by
  rw [mul_add 3]
  exact ((balanced_bound k b).inward_power 3).inward_mul s.tie.first

omit [CharZero K] [IsAlgClosed K] in
theorem weighted (k : ℕ) (b : K) :
    focus 1 2 (3*(2*k+1+14)) ((balanced k b)^3*P) = (balanced k b)^3*lower P := by
  rw [mul_add 3,((balanced_bound k b).inward_power 3).focus_mul s.tie.first,
    (balanced_bound k b).focus_power,balanced_focus]

omit [CharZero K] [IsAlgClosed K] in
theorem degree_weight (ht : border T = stem a g) (k : ℕ) (b : K) :
    (border (balanced k b*T)).natDegree = 2*k+1+14 := by
  rw [map_mul,ht,border_balanced,natDegree_mul (pow_ne_zero _ X_ne_zero) s.sn,natDegree_X_pow,s.sd]

theorem heavy (h : Input P Q R f J a b) (hr : PowerRow 3 ((balanced k b)^3*P) i L)
    (hi : i < 8+k+1+1) (ht : (border T).natDegree = 2*k+1+14)
    (he : x K^3 ∣ (balanced k b)^3*lower P-T^3) :
    2*(2*k+1+14) ≤ L.rootMultiplicity 0 := by
  rw [row_order_zero]
  apply hr.order_of_lift (by decide) (by omega) (by decide) (by decide)
    (by decide : 0 < 3) (h.starts k) (s.bound k b) ht _ (by omega)
  rw [s.weighted]
  exact he

end Stage

theorem Stage.forward_weighted (s : Stage P Q a g) (h : Input P Q R f J a b) (hk : k ≤ 2)
    (ht : (border T).natDegree = 2*k+1+14)
    (he : x K^3 ∣ (balanced k b)^3*lower P-T^3) :
    ∃ S, x K^(8+k+1+1) ∣ (balanced k b)^3*P-S^3 ∧ entry S (8+k+1) 0 = 0 := by
  have hm := (monic_X_pow (2*k+1+14)).mul ((monic_X_sub_C a).pow 2)
  have hd : (X^(2*k+1+14)*(X-C a)^2).natDegree = 2*8+(2*k+1) := by
    rw [(monic_X_pow (2*k+1+14)).natDegree_mul ((monic_X_sub_C a).pow 2)]
    simp only [natDegree_pow,natDegree_X_sub_C,natDegree_X]
    omega
  have hp : border ((balanced k b)^3*P) = (X^(2*k+1+14)*(X-C a)^2)^3 := by
    rw [map_mul,map_pow,border_balanced,h.first,h.factor,← mul_pow,← mul_assoc,← pow_add]
  have hl : Level (dir 1 1) ((balanced k b)^3*P) (3*(2*8+(2*k+1))) := by
    apply (((balanced_level k b).pow 3).mul h.levelP).mono
    rw [dir_one]
    push_cast
    omega
  obtain ⟨S,hS,hs,hx⟩ := Approx.lift (l := 8+k+1+1) (by decide) hm.ne_zero hd hp hl (by
    intro i L hi hr _
    have hv := s.heavy h hr hi ht he
    have hu := h.light_order hr (by omega)
    have hc := coprime_linear (v := X-C a) (z := 0) (by simp [h.sep])
    rw [map_zero,sub_zero] at hc
    have hh := (le_rootMultiplicity_iff hr.nz).mp hv
    rw [map_zero,sub_zero] at hh
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm (2*k+1+14)]
    exact hc.pow.mul_dvd hh ((le_rootMultiplicity_iff hr.nz).mp hu))
  refine ⟨S,hx,balanced_corner (k := k) (n := 3) (e := 8) (by omega) (by decide)
    h.rimP h.levelP h.table.monic hs ?_ hx⟩
  rw [hS,← hd]
  exact hm.coeff_natDegree

theorem Stage.forward (s : Stage P Q a g) (h : Input P Q R f J a b) (hk : k ≤ 2)
    (ht : border T = stem a g) (he : x K^3 ∣ lower P-T^3) :
    ∃ S, x K^(8+k+1+1) ∣ (balanced k b)^3*P-S^3 ∧ entry S (8+k+1) 0 = 0 := by
  apply s.forward_weighted h hk (s.degree_weight ht k b)
  rw [mul_pow,← mul_sub]
  exact dvd_mul_of_dvd_right he _

end J2.SevenPairs

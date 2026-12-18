module

public import J2.Fourteen360.Input
public import J2.Approx.Balanced
public import J2.Approx.PartnerOrder
public import J2.Cluster.Forced

/-! # Lifting the square at the light pair and the fourteenfold point -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {r k i j m n : ℕ}

open Approx
open SevenPairs (stem Plain)

abbrev lower (P : Plane K) := focus 1 2 (2*14) P
abbrev upper (Q : Plane K) := focus 1 2 (5*14) Q

theorem single (h : Chart P Q 2 5 2 5 1) :
    ∃ U V, Shifts 2 5 5 1 P Q U V ∧ Chart U V 2 5 2 5 1 ∧ Tie U V 2 5 1 3 2 :=
  h.forced (by decide +kernel) (by decide) (by decide)

theorem satellite (h : Chart (center z P) Q 2 5 2 5 1) :
    ∃ U, PowerContact 2 P z (2*1) 3 2 U := by
  obtain ⟨U,V,path,h',ht⟩ := single h
  exact ⟨_,path.powerContact h'.first ht.first⟩

namespace Focused
variable (h : Focused r P Q a g)
include h
omit [CharZero K] [IsAlgClosed K] in
theorem sn : stem a g ≠ 0 := mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ h.sep)) h.monic.ne_zero

omit [CharZero K] [IsAlgClosed K] in
theorem sd : (stem a g).natDegree = 14 := by
  rw [stem,natDegree_C_mul (pow_ne_zero _ h.sep),h.degree]

omit [CharZero K] [IsAlgClosed K] in
theorem ord (z : K) : (stem a g).rootMultiplicity z = g.rootMultiplicity z := by
  rw [stem,rootMultiplicity_mul h.sn,rootMultiplicity_C,zero_add]
end Focused

theorem Focused.square (h : Focused 2 P Q a g) (ho : Plain g) :
    ∃ T, border T = stem a g ∧ x K^3 ∣ lower P-T^2 := by
  apply lift_free (by decide) h.first
  intro u L hu hr
  apply GD.dvd_of_orders (pow_ne_zero _ h.sn)
  intro z
  rw [order_pow h.sn,h.ord]
  by_cases hz : 0 < g.rootMultiplicity z
  · have hz' := ho.simple hz
    obtain ⟨V,hv⟩ := satellite (h.child z 1 hz' (by decide))
    have := hv.order hr (by decide) (by decide) (by decide)
    omega
  omega

namespace Input
variable (h : Input 2 P Q R f J a b)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem starts (k : ℕ) : Starts ((balanced k b)^2*P) (2*(2*k+1+14)) := by
  have hs : Starts ((balanced k b)^2) (2*(2*k+1)) := by
    constructor
    · rw [map_pow,border_balanced]; simp
    rw [map_pow,border_balanced,← pow_mul,natTrailingDegree_X_pow,mul_comm]
  have hp : Starts P (2*14) := by
    refine ⟨h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero),?_⟩
    rw [← row_order_zero,h.first,order_pow h.monic.ne_zero,h.root]
  rw [mul_add 2]
  exact hs.mul hp

theorem light_order (hr : PowerRow 2 ((balanced k b)^2*P) i L) (hi : i < 12) :
    2 ≤ L.rootMultiplicity a := by
  have hp : Starts (center a P) (2*2) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,h.light])
  have hw : (border ((balanced k b)^2)).eval a ≠ 0 := by
    rw [map_pow,border_balanced,eval_pow,eval_pow,eval_X]
    exact pow_ne_zero _ (pow_ne_zero _ h.sep)
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower (E := 16) (F := 40) (c := 3)
    hp (by decide) (by decide) (h.centered a) h.jn (by decide +kernel)
  have ht := hr.at_center a
  rw [map_mul,← pow_one (center a P)] at ht
  obtain ⟨D,hd,h'⟩ := ht.with_factor path
  rw [pow_one] at h'
  have hh : (border D).eval 0 ≠ 0 := by
    rw [hd,border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]
    exact hw
  have hu : Starts D 0 := ⟨fun he => hh (by rw [he,eval_zero]),xt_zero hh⟩
  have hv : Bound (inward (↑(4:ℕ)) (↑(1:ℕ))) (D*U) (-((↑(4:ℕ):ℤ)*↑(2*2:ℕ))) := by
    have ht' : Bound (inward 4 1) U (-16) := weaken (v := 1) hb (by decide) (by decide)
    exact ((nonpos D 4 1).mul ht').mono (by decide)
  rw [rootMultiplicity_eq_natTrailingDegree]
  have hh' := h'.initial_order (by decide) (by decide : 0 < 2) (by simpa using hu.mul hs) hv (by decide)
  omega

end Input

namespace Focused
variable (s : Focused 2 P Q a g)
include s

omit [CharZero K] [IsAlgClosed K] in
theorem bound (k : ℕ) (b : K) :
    Bound (inward ↑(1:ℕ) ↑(2:ℕ)) ((balanced k b)^2*P) (-((↑(1:ℕ):ℤ)*↑(2*(2*k+1+14):ℕ))) := by
  rw [mul_add 2]
  exact ((balanced_bound k b).inward_power 2).inward_mul s.tie.first

omit [CharZero K] [IsAlgClosed K] in
theorem weighted (k : ℕ) (b : K) :
    focus 1 2 (2*(2*k+1+14)) ((balanced k b)^2*P) = (balanced k b)^2*lower P := by
  rw [mul_add 2,((balanced_bound k b).inward_power 2).focus_mul s.tie.first,
    (balanced_bound k b).focus_power,balanced_focus]

omit [CharZero K] [IsAlgClosed K] in
theorem degree_weight (ht : border T = stem a g) (k : ℕ) (b : K) :
    (border (balanced k b*T)).natDegree = 2*k+1+14 := by
  rw [map_mul,ht,border_balanced,natDegree_mul (pow_ne_zero _ X_ne_zero) s.sn,natDegree_X_pow,s.sd]

theorem heavy (h : Input 2 P Q R f J a b) (hr : PowerRow 2 ((balanced k b)^2*P) i L)
    (hi : i < 8+k+1+1) (ht : (border T).natDegree = 2*k+1+14)
    (he : x K^3 ∣ (balanced k b)^2*lower P-T^2) :
    (2-1)*(2*k+1+14) ≤ L.rootMultiplicity 0 := by
  rw [row_order_zero]
  apply hr.order_of_lift (by decide) (by omega) (by decide) (by decide)
    (by decide : 0 < 3) (h.starts k) (s.bound k b) ht _ (by omega)
  rw [s.weighted]
  exact he

end Focused

theorem Focused.forward_weighted (s : Focused 2 P Q a g) (h : Input 2 P Q R f J a b) (hk : k ≤ 2)
    (ht : (border T).natDegree = 2*k+1+14)
    (he : x K^3 ∣ (balanced k b)^2*lower P-T^2) :
    ∃ S, x K^(8+k+1+1) ∣ (balanced k b)^2*P-S^2 ∧ entry S (8+k+1) 0 = 0 := by
  have hm := (monic_X_pow (2*k+1+14)).mul ((monic_X_sub_C a).pow 2)
  have hd : (X^(2*k+1+14)*(X-C a)^2).natDegree = 2*8+(2*k+1) := by
    rw [(monic_X_pow (2*k+1+14)).natDegree_mul ((monic_X_sub_C a).pow 2)]
    simp only [natDegree_pow,natDegree_X_sub_C,natDegree_X]
    omega
  have hp : border ((balanced k b)^2*P) = (X^(2*k+1+14)*(X-C a)^2)^2 := by
    rw [map_mul,map_pow,border_balanced,h.first,h.factor,← mul_pow,← mul_assoc,← pow_add]
  have hl : Level (dir 1 1) ((balanced k b)^2*P) (2*(2*8+(2*k+1))) := by
    apply (((balanced_level k b).pow 2).mul h.levelP).mono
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
  refine ⟨S,hx,balanced_corner (k := k) (n := 2) (e := 8) (by omega) (by decide)
    h.rimP h.levelP h.table.monic hs ?_ hx⟩
  rw [hS,← hd]
  exact hm.coeff_natDegree

theorem Focused.forward (s : Focused 2 P Q a g) (h : Input 2 P Q R f J a b) (hk : k ≤ 2)
    (ht : border T = stem a g) (he : x K^3 ∣ lower P-T^2) :
    ∃ S, x K^(8+k+1+1) ∣ (balanced k b)^2*P-S^2 ∧ entry S (8+k+1) 0 = 0 := by
  apply s.forward_weighted h hk (s.degree_weight ht k b)
  rw [mul_pow,← mul_sub]
  exact dvd_mul_of_dvd_right he _

end J2.Fourteen360

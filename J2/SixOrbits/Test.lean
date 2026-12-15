module

public import J2.SixOrbits.Delay
public import J2.Residue.RootSum
public import J2.MomentOrder.Chart
public import J2.OneFifty.Endgame

/-! # The two switched tests on a column with up to two sixfold roots -/

@[expose] public section
noncomputable section
namespace J2.SixOrbits
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f : K[X]} {i : ℕ}

open scoped Classical

structure Column (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Data 3 4 15 4 15 6 P Q R f J where
  masses : ∀ t, f.rootMultiplicity t ≤ 3 ∨ f.rootMultiplicity t = 6

namespace Column
variable (h : Column P Q R f J)
include h

theorem light (hp : 0 < f.rootMultiplicity z) (hl : f.rootMultiplicity z ≤ 3)
    (hi : i ≤ 33) (hv : Value (center z Q) (center z (G*P^2)) (4*f.rootMultiplicity z)
      256 i v) : v = 0 := by
  have hs : PowerSource Q (G*P^2) 60 90 4 :=
    ⟨P,45,2,dvd_mul_left _ _,rfl,h.source.swap⟩
  obtain ⟨_,_,hr,hb,he⟩ := hv
  by_contra hn
  have htt := hr.power_weight (by omega) hb (by omega : i+2*60 < 256)
    (he.trans_ne hn) (hs.centered z) (by omega)
  have ht := mul_le_mul_of_nonneg_right (show (↑(60:ℕ):ℤ)+i-↑(90:ℕ) ≤ 3 by omega)
    (Int.natCast_nonneg (4*f.rootMultiplicity z))
  omega

theorem low (hi : i ≤ 31) (hv : AtIndex Q (P^2) 60 256 i v) : v = 0 := by
  obtain ⟨u,hu,hw⟩ := hv.root_sum (r := 4) (m := 15) (c := 1)
    (by simpa using h.second)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← hu]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp ht
  have hv := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  rcases h.masses t with hl|he
  · exact h.light (G := 1) hp hl (by omega : i ≤ 33) (by simpa using hv)
  rw [he,map_pow] at hv
  exact (plain (h.chart he (by decide)) hv).1 (by omega)

theorem tests (a : K) : AtIndex Q (P^2) 60 256 33 0 ∧
    AtIndex Q ((y K-MvPolynomial.C a)*P^2) 60 256 33 0 := by
  have hg : (border Q).natDegree = 60 := by rw [h.second,natDegree_pow,h.degree]
  have ht (g : K[X]) (hm : g.Monic) (hd : g.natDegree ≤ 1) :
      AtIndex Q (vertical g*P^2) 60 256 33 0 := by
    refine MomentOrder.power_top h.source.swap (by decide) h.table.second h.table.first hg
      (by decide) (by decide) (E' := 300) rfl (F' := 225) rfl (by decide)
      rfl hm (by omega) ?_
    intro q hq j hj
    have he : q = 0 := by omega
    subst q
    refine ⟨1,monic_one,natDegree_one,fun w hw => h.low (by omega : j ≤ 31) ?_⟩
    simpa using hw
  exact ⟨by simpa using ht 1 monic_one (by simp),
    by simpa using ht (X-C a) (monic_X_sub_C _) (by simp)⟩

omit [CharZero K] [IsAlgClosed K] in
theorem other (hz : f.rootMultiplicity z = 6) :
    ∃ a : K, a ≠ z ∧ ∀ t, t ≠ z → f.rootMultiplicity t = 6 → t = a := by
  by_cases hh : ∃ a : K, a ≠ z ∧ f.rootMultiplicity a = 6
  · obtain ⟨a,ha,ho⟩ := hh
    refine ⟨a,ha,fun t ht he => ?_⟩
    by_contra hn
    have := three_orders h.monic.ne_zero ht hn ha.symm
    rw [he,hz,ho,h.degree] at this
    omega
  exact ⟨z+1,by simp,fun t ht he => False.elim (hh ⟨t,ht,he⟩)⟩

end Column

theorem Column.impossible (h : Column P Q R f J) (hz : f.rootMultiplicity z = 6) :
    False := by
  obtain ⟨a,ha,hu⟩ := h.other hz
  obtain ⟨h₀,h₁⟩ := h.tests a
  obtain ⟨u,_,hw⟩ := h₀.root_sum (r := 4) (m := 15) (c := 1) (by simpa using h.second)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  obtain ⟨v,hv,ht⟩ := h₁.root_sum (r := 4) (m := 15) (c := 1) (by simpa using h.second)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hc (t : K) (he : f.rootMultiplicity t = 6) :
      u t ≠ 0 ∧ v t = (t-a)*u t := by
    have hr := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity t by omega)
    have h' := hw t hr
    have h'' := ht t hr
    rw [he,map_pow] at h'
    rw [he,map_mul,map_pow] at h''
    have g := h.chart he (by decide)
    refine ⟨(plain g h').2 rfl,?_⟩
    simpa [border_center] using weighted g h' h''
  rw [Finset.sum_eq_single_of_mem z ((GD.root_mem h.monic.ne_zero).mpr (by omega))] at hv
  · exact mul_ne_zero (sub_ne_zero.mpr ha.symm) (hc z hz).1 ((hc z hz).2.symm.trans hv)
  intro t hh hn
  rcases h.masses t with hl|he
  · have hp := (GD.root_mem h.monic.ne_zero).mp hh
    exact h.light hp hl le_rfl (ht t ((rootMultiplicity_pos h.monic.ne_zero).mp hp))
  rw [(hc t he).2,hu t hn he,sub_self,zero_mul]

end J2.SixOrbits

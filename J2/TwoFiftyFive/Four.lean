module

public import J2.Poles.UnitValues
public import J2.Poles.WeightValue
public import J2.Poles.IntegerDouble
public import J2.Cover.Weighted
public import J2.Cover.Full
public import J2.Residue.LevelZero
public import J2.Residue.RootSum

/-! # The weight-two sum on the fourfold cover of the column of degree seventeen -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {z J v : K} {L f F : Polynomial K}
open scoped Classical

abbrev Four (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 2 3 17 13 17 21 P Q R f J

def doubles (f : Polynomial K) := f.roots.toFinset.filter (fun z => f.rootMultiplicity z = 2)

omit [CharZero K] [IsAlgClosed K] in
theorem mem_doubles : z ∈ doubles f ↔ f.rootMultiplicity z = 2 := by
  by_cases hn : f = 0
  · simp [hn,doubles]
  rw [doubles,Finset.mem_filter,GD.root_mem hn,and_iff_right_of_imp (fun h => by omega)]

theorem four_local (h : Four P Q R f J) (hz : f.rootMultiplicity z = 2)
    (hv : Value (center z P) (center z Q) 4 128 24 v) :
    9*v^3*(amplitude f 2 z)^2 = -J := by
  obtain ⟨F,hf,hF⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hf
  obtain ⟨A,B,T,he,hd,hr,hdiv⟩ := (h.chart hz (by decide)).contribution
    h.first h.second (h.centered z) (a := 8) (b := 1) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hf hv
  rw [amplitude_factor hf]
  simp only [Nat.cast_one,one_mul,div_one] at he
  exact Poles.Square.integer_double he hF hd hr hdiv

theorem four_sum (h : Four P Q R f J) (hz : f.rootMultiplicity 0 = 1)
    (hu : Cover.Character 17 4 34 P) (hv : Cover.Character 17 4 51 Q)
    (ht : ∀ z, f.rootMultiplicity z ≤ 2) :
    ∃ w : K → K, (∑ z ∈ doubles f, w z) = 0 ∧
      (∀ z ∈ doubles f, ∀ t ∈ doubles f, t^4 = z^4 → w z = w t) ∧
      ∀ z ∈ doubles f, 9*(w z)^3*(amplitude f 2 z)^2 = -J*z^6 := by
  obtain ⟨U,V,T,g,hg⟩ := h.unit_values (by decide) (by decide)
    (by omega) (by omega) (by norm_num; omega)
  have h₀ : AtIndex P Q (2*17) 128 24 (entry R 24 (2*17-1)) :=
    ⟨_,_,h.table.forward 128,rfl⟩
  have h₁ : AtIndex U ((y K)^2*V) (2*17) 128 24 0 :=
    above_level (γ := 1) (n := 53) g.table.first
      (((bound_y K (dir 1 1)).pow 2).mul g.table.second)
      (g.first.trans_ne (pow_ne_zero _ g.monic.ne_zero))
      (by rw [g.first,natDegree_pow,g.degree]) (by decide) (by decide) (by decide)
  obtain ⟨w,_,hw⟩ := h₀.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  obtain ⟨u,he,hh⟩ := h₁.root_sum (c := 1) (by rw [map_one,one_mul,g.first])
    one_ne_zero g.monic g.degree (by decide) (by decide) (by decide)
  have hw' (z : K) (hx : z ∈ doubles f) : Value (center z P) (center z Q) 4 128 24 (w z) := by
    have ho := mem_doubles.mp hx
    simpa only [ho] using hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  refine ⟨fun z => z^2*w z,?_,?_,?_⟩
  · rw [← he]
    refine Finset.sum_congr rfl (g := u) ?_ |>.trans (Finset.sum_subset
      (Finset.filter_subset _ _) ?_)
    · intro z hx
      have ho := mem_doubles.mp hx
      have h₂ := hh z ((rootMultiplicity_pos g.monic.ne_zero).mp (by omega))
      rw [ho] at h₂
      have h₃ := (g.chart ho (by decide)).weight_value (a := 8) (b := 1)
        (by decide +kernel) (by decide) rfl rfl (by decide : 8*(2*2)+(8*(3*2)+1) ≤ 1*128)
        (hg z _ _ _ _ (by decide : 0 < 4) (hw' z hx)) h₂
      simpa using h₃.symm
    intro z hx hne
    rw [mem_doubles] at hne
    have ho := (GD.root_mem g.monic.ne_zero).mp hx
    have h₂ := hh z ((rootMultiplicity_pos g.monic.ne_zero).mp ho)
    rw [show f.rootMultiplicity z = 1 by have := ht z; omega] at h₂
    obtain ⟨_,_,hp,hq,hr⟩ := h₂
    by_contra hn
    exact absurd (hp.power_weight (by decide) hq (by decide : 24+2*34 < 128)
      (hr.trans_ne hn) ((g.source.multiple ((y K)^2)).centered z) (by decide)) (by decide)
  · intro z hx t hy hzt
    have hn : z ≠ 0 := by rintro rfl; rw [mem_doubles] at hx; omega
    exact Cover.weighted_agree hu hv (by decide) (a := 1) (by decide) (by decide)
      (by decide) (by decide) hn hzt (hw' z hx) (hw' t hy)
  intro z hx
  linear_combination z^6*four_local h (mem_doubles.mp hx) (hw' z hx)

end J2.TwoFiftyFive

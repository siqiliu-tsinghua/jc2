module

public import J2.Four363.Read
public import J2.Four363.Clock
public import J2.RatioMoment.Table
public import J2.Residue.RootSum

/-! # The global fourth-degree test and its restriction to the fourfold roots -/

@[expose] public section
noncomputable section
namespace J2.Four363
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable [IsAlgClosed K]

open MomentOrder RatioMoment

theorem moments_control (h : Face 3 11 3 2 9 P Q f J)
    (hw : RatioMoment.Control (P^3) (Q^1) 81 27 33) (h₀ : f.rootMultiplicity 0 = 1)
    (hm : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 4) (hg : g.natDegree ≤ 4) :
    ∃ v : K → K, (∑ t ∈ group f 4, v t) = 0 ∧
      ∀ t, f.rootMultiplicity t = 4 →
        Value (center t (P^3)) (center t (vertical g*Q)) 36 128 8 (v t) := by
  have hc : (group f 4).card ≤ 2 := by
    have ht := group_lt (k := 4) h.monic.ne_zero (z := 0) (by omega) (by omega)
    rw [h.degree] at ht
    omega
  have hq := RatioMoment.quiet_group h hw hm (i := 7) (N := 128)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 8 11) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  have hv := RatioMoment.poly (i := 8) (N := 128) (by decide) hw.monic hw.degree
    (fun j hj => hw.vanish (by decide) (fun n hn => hq n (by omega)) (by omega)) g hg
  rw [pow_one] at hv
  obtain ⟨v,he,ht⟩ := hv.root_sum (r := 9) (m := 9) (f := f) (c := 1)
    (by rw [map_pow,h.first,← pow_mul,map_one,one_mul]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  refine ⟨v,?_,?_⟩
  · rw [← he]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t hmem hn
    have hh := (GD.root_mem h.monic.ne_zero).mp hmem
    have hl := (hm t).resolve_right (fun ho => hn ((mem_group (by decide : 0 < 4)).mpr ho))
    have h₁ := ht t ((rootMultiplicity_pos h.monic.ne_zero).mp hh)
    have hs := ((h.source.power 1).denominator (by decide : 0 < 3)).centered t
    rw [pow_one] at hs
    rw [map_mul] at h₁
    exact ratio_light hs (by decide) (l := 9) (by decide) (by decide) (by omega) (by omega) h₁
  intro t h₁
  have hs := ht t ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rwa [h₁] at hs

theorem data_control (h : Data 3 11 3 2 9 4 P Q R f J) :
    RatioMoment.Control (P^3) (Q^1) 81 27 33 :=
  RatioMoment.of_table h.table (by decide) (by decide) h.source (by decide)
    (E' := 99) (F' := 363) rfl rfl (by decide) (by decide : 0 < 3) 1

theorem moments (h : Data 3 11 3 2 9 4 P Q R f J) (h₀ : f.rootMultiplicity 0 = 1)
    (hm : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 4) (hg : g.natDegree ≤ 4) :
    ∃ v : K → K, (∑ t ∈ group f 4, v t) = 0 ∧
      ∀ t, f.rootMultiplicity t = 4 →
        Value (center t (P^3)) (center t (vertical g*Q)) 36 128 8 (v t) := by
  exact moments_control h.toFace (data_control h) h₀ hm hg

end J2.Four363

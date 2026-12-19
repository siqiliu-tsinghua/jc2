module

public import J2.ThreeEightyFour.AtlasFifth
import J2.Residue.Weight
import J2.Residue.RootSum
import J2.Poles.TwoContributors
import J2.Poles.WeightValue
import J2.Cover.Representatives

/-! # The second moment on the quotient and the exclusion of two double orbits -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

open scoped Classical

variable {l : List ℕ} {u : K → K}

theorem Stage.directed (h : Stage P Q f L J l) (hl : ∀ n ∈ l, n ≤ 2)
    (ha : a ≠ 0) (hg : border G = C a*X^4) (ht : AtIndex P (G*Q) 48 2048 11 0)
    (hu : ∀ z ∈ f.roots.toFinset,
      Value (center z P) (center z Q) (2*f.rootMultiplicity z) 2048 11 (u (z^4))) :
    (∑ t ∈ L.roots.toFinset, t*u t) = 0 := by
  obtain ⟨w,hs,hw⟩ := ht.root_sum (r := 2) (m := 24) (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have he (z : K) (hz : z ∈ f.roots.toFinset) : w z = a*(z^4*u (z^4)) := by
    have ho := (GD.root_mem h.monic.ne_zero).mp hz
    have hn : z ≠ 0 := by
      rintro rfl
      rw [h.orbit.order_zero] at ho
      exact (lt_irrefl _) ho
    have h₂ : f.rootMultiplicity z ≤ 2 := by
      rw [h.orbit.order hn] at ho ⊢
      exact hl _ (h.orders ▸ (Opposite.masses_mem L).mpr
        ⟨_,(GD.root_mem h.orbit.ne).mpr ho,rfl⟩)
    have hv := hu z hz
    have hx := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp ho)
    rcases (by omega : f.rootMultiplicity z = 2 ∨ f.rootMultiplicity z = 1) with h₀|h₀
    · rw [h₀] at hv hx
      have hy := (h.chart h₀ (by decide)).weight_value (a := 11) (b := 3)
        (by decide +kernel) (by decide) rfl rfl (by decide) hv hx
      rwa [hg,eval_mul,eval_C,eval_pow,eval_X,mul_assoc] at hy
    rw [h.light_through (l := 1) (n := 11) ho (by omega) (by decide)
      (by decide) (by decide) le_rfl hv,mul_zero,mul_zero]
    rw [h₀] at hx
    obtain ⟨B,R,hr,hb,hr'⟩ := hx
    by_contra hne
    have hh := hr.power_weight (by decide) hb (by decide) (hr'.trans_ne hne)
      ((h.source.multiple G).centered z) (by decide)
    norm_num at hh
  rw [Finset.sum_congr rfl he,← Finset.mul_sum] at hs
  obtain ⟨g,hg,_,hg'⟩ := h.orbit.zero_sum ((mul_eq_zero.mp hs).resolve_left ha)
    (by intro _ _ _ _ he; rw [he])
  simpa only [hg] using hg'

theorem Stage.two_doubles (h : Stage P Q f L J [2,2,1,1])
    (ha : a ≠ 0) (hg : border G = C a*X^4) (ht : AtIndex P (G*Q) 48 2048 11 0) :
    False := by
  obtain ⟨u,hs,hu⟩ := h.amplitudes
  have hw := h.directed (by simp) ha hg ht hu
  have hf {x : K} := h.support (a := x) (by simp) hu
  have h₀ (x : K) (hx : x ∈ L.roots.toFinset) (hn : x ∉ group L 2) : u x = 0 :=
    Classical.byContradiction fun hv => hn ((hf hx).mp hv)
  have sub : group L 2 ⊆ L.roots.toFinset := Finset.filter_subset _ _
  rw [← Finset.sum_subset sub h₀] at hs
  rw [← Finset.sum_subset sub (fun t ht hn => by rw [h₀ t ht hn,mul_zero])] at hw
  obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp
    (show (group L 2).card = 2 by rw [count_group,h.orders]; decide)
  rw [he,Finset.sum_pair hxy] at hs hw
  have hx : x ∈ group L 2 := by simp [he]
  apply mul_ne_zero (sub_ne_zero.mpr hxy) ((hf (sub hx)).mpr hx)
  linear_combination hw-y*hs

end J2.ThreeEightyFour.Atlas

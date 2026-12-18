module

public import J2.Orbit360.Combined

/-! # Retaining the first five central rows -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}


variable {γ δ : K}

theorem Ratio.unique (h : Ratio P Q U r i) (g : Ratio P Q V n j)
    (hn : entry P 0 0 ≠ 0) (hk : k ≤ r) (hk' : k ≤ n) (hl : l ≤ i) (hl' : l ≤ j) :
    entry U k l = entry V k l := by
  induction ht : k+l using Nat.strong_induction_on generalizing k l with
  | h t ih =>
    have hh := (h k hk l hl).trans (g k hk' l hl').symm
    rw [entry_mul,entry_mul,Finset.sum_range_succ' _ k,Finset.sum_range_succ' _ k] at hh
    have hs (u w : ℕ) (hu : u ≤ k) (hw : w ≤ l) (he : 0 < u+w) :
        entry U (k-u) (l-w) = entry V (k-u) (l-w) :=
      ih _ (by omega) (by omega) (by omega) (by omega) (by omega) rfl
    apply mul_left_cancel₀ hn
    have he : (∑ x ∈ Finset.range k, ∑ y ∈ Finset.range (l+1),
        entry P (x+1) y * entry U (k-(x+1)) (l-y)) =
       ∑ x ∈ Finset.range k, ∑ y ∈ Finset.range (l+1),
        entry P (x+1) y * entry V (k-(x+1)) (l-y) := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [hs (x+1) y (Finset.mem_range.mp hx) (Nat.le_of_lt_succ (Finset.mem_range.mp hy))
        (by omega)]
    rw [he] at hh
    have hw := add_left_cancel hh
    rw [Finset.sum_range_succ',Finset.sum_range_succ',Nat.sub_zero,Nat.sub_zero] at hw
    have hv : (∑ y ∈ Finset.range l, entry P 0 (y+1)*entry U k (l-(y+1))) =
        ∑ y ∈ Finset.range l, entry P 0 (y+1)*entry V k (l-(y+1)) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have := Finset.mem_range.mp hy
      simpa using congrArg (entry P 0 (y+1)*·) (hs 0 (y+1) (by omega) (by omega) (by omega))
    simp only [hv] at hw
    exact add_left_cancel hw

theorem test_flat (γ δ : K) (l : ℕ) :
    Bound (inward 1 3) (test γ δ ^ l) (-(l:ℤ)) ∧
    x K^5 ∣ ang 1 3 l (test γ δ^l) - MvPolynomial.C 1 := by
  let W := MvPolynomial.C γ*x K^2*(y K+MvPolynomial.C δ)^2
  have hw : Bound (inward 1 3) W (-6) :=
    ((bound_C _ _).mul ((bound_x _ _).pow 2) |>.mul
      ((nonpos (y K+MvPolynomial.C δ) 1 3).pow 2)).mono (by decide)
  have ht : Bound (inward 1 3) (test γ δ) (-1) :=
    (bound_y K _).add (hw.mono (by decide))
  have hh : x K^5 ∣ ang 1 3 1 (test γ δ) - 1 := by
    have hy : ang 1 3 1 (y K) = 1 := by simpa using ang_y (K := K) 1 3 1
    have hc : ang 1 3 1 (test γ δ) = ang 1 3 1 (y K)+ang 1 3 1 W := map_add ..
    erw [hc,hy,add_sub_cancel_left,ang,hw.reindex_raise (by decide : (-6:ℤ) ≤ -↑(1:ℕ))]
    exact dvd_mul_right _ _
  have ha := ang_power (a := 1) (b := 3) (m := 1) ht l
  rw [mul_one] at ha
  refine ⟨(ht.pow l).mono (by omega),?_⟩
  rw [ha,map_one]
  simpa only [one_pow] using hh.trans (sub_dvd_pow_sub_pow (ang 1 3 1 (test γ δ)) 1 l)

variable [CharZero K] [IsAlgClosed K] {f : Polynomial K} {J : K}
open scoped Classical

theorem Octic.combined (h : Octic P Q f J γ δ) (g : Mixed f) :
    ∃ v u : K, Value (P^2) (test γ δ ^ 2 * Q^2) 24 160 5 v ∧
      Value Q (test γ δ ^ 2 * P^2) 16 160 5 u ∧ v+2*u = 0 := by
  obtain ⟨v,hv,hv'⟩ := AtIndex.root_sum (r := 6) (m := 8) h.square (c := 1)
    (by rw [map_pow,h.first,map_one,one_mul,← pow_mul]) one_ne_zero
    h.monic h.degree (by decide) (by decide) (by decide)
  obtain ⟨u,hu,hu'⟩ := AtIndex.root_sum (r := 4) (m := 8) h.reciprocal (c := 1)
    (by rw [h.second,map_one,one_mul]) one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have h₀ := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by rw [g.1]; decide)
  have h₁ := hv' _ h₀
  have h₂ := hu' _ h₀
  simp only [g.1,center,map_zero,add_zero,subst_id] at h₁ h₂
  refine ⟨v 0,u 0,h₁,h₂,?_⟩
  have hh : (∑ z ∈ f.roots.toFinset, (v z+2*u z)) = 0 := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hv,hu,mul_zero,zero_add]
  rw [Finset.sum_eq_single_of_mem (0:K)
    ((GD.root_mem h.monic.ne_zero).mpr ((rootMultiplicity_pos h.monic.ne_zero).mpr h₀))] at hh
  · exact hh
  intro z hz hn
  have hp := (GD.root_mem h.monic.ne_zero).mp hz
  have hs := le_antisymm (g.2 z hn) hp
  have hr := (rootMultiplicity_pos h.monic.ne_zero).mp hp
  exact simple_pair h hs (by simpa only [hs] using hv' z hr) (by simpa only [hs] using hu' z hr)

end J2.Orbit360

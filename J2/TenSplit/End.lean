module

public import J2.TenSplit.Heavy
public import J2.TenSplit.Arcs
public import J2.Differential.Orders
public import J2.Approx.WeightedLift
public import J2.Pivot.Lower
public import J2.OneFifty.Endgame

/-! # The order constraints at the three centres -/

@[expose] public section
noncomputable section
namespace J2.TenSplit
open Polynomial Residue Poles Cluster CommonRow Differential

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K}
    {z w J : K} {f g h : K[X]} {n : ℕ}

theorem counts (d k n a b c u v t : ℕ)
    (hs : n+d = 48*k+16) (hd : a+b+c ≤ d)
    (h₀ : 60 ≤ n+4*u) (hw : 57 ≤ n+8*v) (hl : n+8*v = 57 → 2 ≤ v)
    (hz : 740 ≤ 12*n+19*t)
    (ha : 48*a = d*12 ∨ 1+k*12+u ≤ 12+a)
    (hb : 48*b = d*6 ∨ 1+k*6+v ≤ 6+b)
    (hc : 48*c = d*30 ∨ 1+k*30+t ≤ 30+c)
    (hne : 48*a < d*12 ∨ 48*b < d*6 ∨ 48*c < d*30) : False := by
  have he : 2*d ≤ 8*a := by omega
  have hf : d ≤ 8*b := by omega
  have hg : 8*c < 5*d := by omega
  have hg' : 5*d ≤ 8*c+3 := by omega
  have hr : 8*b ≤ d+3 := by omega
  have ht : 8*a ≤ 2*d+3 := by omega
  have hu : 8*a = 2*d ∨ 8*a = 2*d+2 := by omega
  rcases hu with h|h <;> omega

omit [CharZero K] in
theorem no_fourth {v : K} (hd : f.natDegree = 16) (hz : z ≠ 0) (hw : w ≠ 0)
    (hw' : w ≠ z) (h₀ : f.rootMultiplicity 0 = 4) (h₁ : f.rootMultiplicity w = 2)
    (h₂ : f.rootMultiplicity z = 10) (hv : v ≠ 0) (hv' : v ≠ w) (hv'' : v ≠ z) :
    f.rootMultiplicity v = 0 := by
  classical
  have ht := Pivot.Point.sum_bound f {v,w,z,0}
  simpa [hv,hv',hv'',hw,hw',hz,h₀,h₁,h₂,hd] using ht

theorem exclude (h : Face 3 5 16 3 16 P Q f J)
    (hz : z ≠ 0) (hw : w ≠ 0)
    (h₀ : f.rootMultiplicity 0 = 4) (h₁ : f.rootMultiplicity w = 2)
    (h₂ : f.rootMultiplicity z = 10) (ht : Bound (dir 1 1) P 48) : False := by
  have hw' : w ≠ z := by rintro rfl; omega
  have hno {v : K} := no_fourth (v := v) h.degree hz hw hw' h₀ h₁ h₂
  obtain ⟨i,hi⟩ := CommonRow.index h (z := z) (by omega) (by omega)
  obtain ⟨rfl,hs⟩ := heavy (h.chart h₂ (by decide)) hi h₂
  obtain ⟨p,hp,hu,_⟩ := origin h hi h₀
  obtain ⟨q,hq,hv,hwq⟩ := double h hi h₁
  have hp' := arc_starts h.first h.monic.ne_zero h₀ hp
  have hq' := arc_starts h.first h.monic.ne_zero h₁ hq
  have hl : Level (dir 1 1) P (3*16) := ht
  obtain ⟨T,_,hb,hd⟩ := Approx.lift_bounded (l := 17) h.left h.monic.ne_zero h.degree
    h.first (by decide : (0:ℤ) ≤ 1) hl (by
      intro i L hi hr
      apply GD.dvd_of_orders (pow_ne_zero _ h.monic.ne_zero)
      intro v
      rw [order_pow h.monic.ne_zero]
      by_cases hv₀ : v = 0
      · rw [hv₀,h₀]
        exact at_arc_lift (a := 4) hp hp' (by decide) hu rfl (by omega) hr
      by_cases hv₁ : v = w
      · rw [hv₁,h₁]
        exact at_arc_lift (a := 8) hq hq' (by decide) hv rfl (by omega) hr
      by_cases hv₂ : v = z
      · rw [hv₂,h₂]
        exact hs.lift hr (by omega)
      rw [hno hv₀ hv₁ hv₂]
      simp)
  obtain ⟨hne,hc⟩ := hs.detect hd
  obtain ⟨n,L,hL⟩ := First.exists_of_ne hne
  have ha := arc_order (a := 4) (b := 1) hp hp' (by decide) h.left hu hd (by decide) (by decide) hL
  obtain ⟨hB,hB'⟩ := double_order h h₁ hq hv hwq hd hL
  obtain ⟨k,d,G,hG,hn,hd',⟨v,hv'⟩,hr⟩ := Differential.test
    (l := 1) (E := 48) (F := 16) ht hb (by decide)
    (by rw [h.first,natDegree_pow,h.degree]) hL
  have htot := three_orders hG hw.symm hz.symm hw'
  have h₃ := hr 0
  have h₄ := hr w
  have h₅ := hr z
  rw [h.first,order_pow h.monic.ne_zero,h₀] at h₃
  rw [h.first,order_pow h.monic.ne_zero,h₁] at h₄
  rw [h.first,order_pow h.monic.ne_zero,h₂] at h₅
  rw [h.first,order_pow h.monic.ne_zero] at hv'
  refine counts _ _ _ _ _ _ _ _ _ hn (htot.trans (by omega)) (by simpa using ha)
    hB hB' (hc hL) h₃ h₄ h₅ ?_
  by_cases hv₀ : v = 0
  · rw [hv₀,h₀] at hv'
    exact Or.inl hv'
  by_cases hv₁ : v = w
  · rw [hv₁,h₁] at hv'
    exact Or.inr (Or.inl hv')
  by_cases hv₂ : v = z
  · rw [hv₂,h₂] at hv'
    exact Or.inr (Or.inr hv')
  rw [hno hv₀ hv₁ hv₂,mul_zero,mul_zero] at hv'
  omega

end J2.TenSplit

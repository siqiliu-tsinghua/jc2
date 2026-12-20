module

public import J2.FourHundred.FifteenTwoSplit

/-! # Carrying the constant and first moments through the integral split -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

namespace Integral

theorem select (h : Integral P Q U V f z) (hj : j ≤ 6)
    (hv : AtIndex ((left U)^2) (G*right V) 60 128 j v) :
    Value ((center z (left U))^2) (center z (G*right V)) 32 128 j v := by
  obtain ⟨a,ha,hw⟩ := h.sheet.sum (by omega) hv
  have hf := h.sheet.monic.ne_zero
  have hz := (rootMultiplicity_pos hf).mp (by rw [h.heavy]; decide)
  have hu := hw z hz
  rw [h.heavy] at hu
  rw [← ha,Finset.sum_eq_single_of_mem z ((GD.root_mem hf).mpr
      (by rw [h.heavy]; decide))]
  · exact hu
  intro t ht hn
  have ht' := (GD.root_mem hf).mp ht
  have hr := h.other t hn
  have ht₁ := hw t ((rootMultiplicity_pos hf).mp ht')
  rw [map_mul] at ht₁
  refine weight (squared (h.sheet.source.centered t)) ht₁ (by omega) (by omega)
    (by omega) ?_
  push_cast
  nlinarith

theorem before (h : Integral P Q U V f z) (hi : i < 22)
    (hv : Value (P^2) (G*Q) 60 512 i v) : v = 0 := by
  obtain ⟨G',hv'⟩ := shift_weight h.path (by decide) hv
  by_contra hn
  obtain ⟨j,W,hj,hw⟩ := through h.tie (by decide) hv' hn (m:=128) (by decide)
  have hh := h.select (by omega) hw
  rw [map_mul] at hh
  exact hn (low (h.sheet.chart z h.heavy (by decide)) (by omega) hh)

omit [CharZero K] [IsAlgClosed K] in
theorem read (h : Integral P Q U V f z) (hv : Value (U^2) (y K^p*V) 60 512 i v)
    (hp : p ≤ 10) (hj : j+16+p = i) :
    AtIndex ((left U)^2) (y K^p*right V) 60 128 j v := by
  have u : Value (U^2) (y K^p*V^1) (2*(2*15)) 512 i v := by rwa [pow_one V]
  have t := h.tie
  have g := u.weighted_child (j:=j) (M:=128) (by decide) t.ap t.bp
    (t.first.inward_power 2) t.second (by omega) (by omega)
  rw [t.first.focus_power,pow_one] at g
  exact g

end Integral

namespace Integral

theorem linear (h : Integral P Q U V f z)
    (h₀ : Before (U^2) V 60 512 i 10) (hi : i ≤ 23)
    (hj : j+17 = i) (hv : Value (U^2) (y K^1*V) 60 512 i v) :
    Value ((center z (left U))^2) (y K^1*center z (right V)) 32 128 j v := by
  have hw := h.select (j:=j) (by omega) (h.read hv (by decide) (by omega))
  have ht := h.select (j:=j) (by omega) (h.read (h₀ (j+16) (by omega) 0 (by decide))
    (by decide) (by omega))
  rw [pow_zero,one_mul] at ht
  have u := hw.add (ht.pad (-z) 0)
  rw [mul_zero,add_zero] at u
  convert u using 1
  simp only [map_mul,pow_one,pow_zero,one_mul,center,subst_y,map_neg]
  ring

theorem first (h : Integral P Q U V f z)
    (h₀ : Before (P^2) Q 60 512 i 10) (hi : 22 ≤ i) (hn : i ≤ 23)
    (hv : Value (P^2) (y K^1*Q) 60 512 i v) : v = 0 ↔ i < 23 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 17 ≤ i by omega)
  have u := h₀.along (by omega) (by omega) (by decide) h.path (by decide) le_rfl hv
  have hp : Before (U^2) V 60 512 (j+17) 10 :=
    fun l hl p hq => h₀.along (by omega) (by omega) (by decide) h.path hq hl.le
      (h₀ l hl p hq)
  have hw := h.linear hp hn rfl u
  rw [octuple_linear (h.sheet.chart z h.heavy (by decide)) (by omega)
    (by omega) (i:=j) (hp:=?_) hw]
  · omega
  intro l hl p hq
  rcases Nat.eq_zero_or_pos p with rfl|hpos
  · have ht := h.select (j:=l) (by omega)
      (h.read (hp (l+16) (by omega) 0 (by decide)) (by decide) (by omega))
    simpa only [pow_zero,one_mul] using ht
  · obtain rfl : p = 1 := by omega
    exact h.linear (i:=l+17) (fun i hi => hp i (by omega)) (by omega)
      rfl (hp (l+17) (by omega) 1 (by decide))

theorem high (h : Integral P Q U V f z)
    (h₀ : Before (P^2) Q 60 512 i 10) (hi : 22 ≤ i) (hn : i ≤ 23)
    (hp : 2 ≤ p) (hp' : p ≤ 10)
    (hv : Value (P^2) (y K^p*Q) 60 512 i v) : v = 0 := by
  have u := h₀.along (by omega) (by omega) (by decide) h.path hp' le_rfl hv
  by_cases he : i < 16+p
  · exact lower (by decide) h.tie.ap h.tie.bp (h.tie.first.inward_power 2) h.tie.second
      (p:=p) (G:=1) (by rwa [mul_one]) (by omega) (by omega)
  have hw := h.select (j:=i-(16+p)) (by omega) (h.read u hp' (by omega))
  rw [map_mul] at hw
  exact low (h.sheet.chart z h.heavy (by decide)) (by omega) hw


end Integral

end J2.FourHundred.FifteenTwo

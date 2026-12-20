module

public import J2.FourHundred.FifteenThreeAngle
public import J2.Residue.SwitchedDelay
public import J2.FourHundred.AxisSum
import J2.Residue.Regular

/-! # Selecting the twelvefold point after the first integral translation -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

namespace Integral

theorem select (h : Integral P Q U V f z) (hj : j < 10)
    (hv : AtIndex (right V) (G*(left U)^2) 75 128 j v) :
    Value (center z (right V)) (center z (G*(left U)^2)) 60 128 j v := by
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
  have hs : PowerSource (right V) (G*(left U)^2) 25 30 2 :=
    ⟨left U,15,2,dvd_mul_left _ _,rfl,h.sheet.source.swap⟩
  rw [show f.rootMultiplicity t = 1 by omega] at ht₁
  obtain ⟨B,R,hw',hb,he⟩ := ht₁
  rw [← he]
  by_contra hn'
  have := hw'.power_weight (by decide) hb (by omega) hn' (hs.centered t) (by decide)
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem expand (h : Integral P Q U V f z) (p : ℕ)
    (hG : zoom 1 1 G = x K^l*H) :
    zoom 1 1 ((y K-MvPolynomial.C z*x K)^p*G*U^2) =
      x K^(p+l+90)*((y K-MvPolynomial.C z)^p*H*(left U)^2) := by
  have hx : zoom 1 1 U = x K^45*left U := zoom_eq (m := 45) h.tie.first
  have hy : zoom 1 1 (y K-MvPolynomial.C z*x K) = x K*(y K-MvPolynomial.C z) := by
    simp [zoom]
    ring
  rw [map_mul,map_mul,map_pow,hy,hG,map_pow,hx,pow_add,pow_add,mul_pow,mul_pow,← pow_mul]
  ring

theorem lower (h : Integral P Q U V f z) (hp : p ≤ 10) (hl : l ≤ 1)
    (hv : Value V ((y K-MvPolynomial.C z*x K)^p*G*U^2) 75 512 i v)
    (hg : x K^l ∣ zoom 1 1 G) (hn : v ≠ 0) : 106+7*p+5*l ≤ 5*i := by
  obtain ⟨W,hW⟩ := hg
  have he := h.expand p hW
  have hi := hv.zoom_min hn (by decide) h.tie.ap h.tie.bp h.tie.second
    (show x K^(p+l+90) ∣ _ from ⟨_,he⟩) (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' hi
  by_cases hlt : j < 10
  · have hv' := h.select hlt (hv.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.second
      he hj.symm (by omega))
    simp [center] at hv'
    have := tip_min (h.sheet.chart z h.heavy (by decide)) hv' hn hp
    omega
  omega

theorem exact_term (h : Integral P Q U V f z) (he : p = 2 ∧ i = 24 ∨ p = 7 ∧ i = 31)
    (hv : Value V ((y K-MvPolynomial.C z*x K)^p*U^2) 75 512 i 0) : False := by
  have hg := h.expand p (l := 0) (G := 1) (H := 1) (by simp)
  rw [mul_one,mul_one] at hg
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hw := h.select (j := 6) (by decide)
      (hv.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.second hg rfl (by decide))
    apply tip_2 (h.sheet.chart z h.heavy (by decide))
    simpa [center] using hw
  · have hw := h.select (j := 8) (by decide)
      (hv.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.second hg rfl (by decide))
    apply tip_7 (h.sheet.chart z h.heavy (by decide))
    simpa [center] using hw

end Integral

end J2.FourHundred.FifteenThree

module

public import J2.Poles.Angle
public import J2.Poles.DoubleForm
public import J2.Poles.Cancel

/-! # The common cubic invariant of all terminal double roots -/

@[expose] public section
noncomputable section
namespace J2.Poles.Data
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
  {f : Polynomial K} {J : K} {r s c D B γ i d : ℕ} {xs : List K}

theorem double_cancel (g : Data r s D c B γ P Q R f J)
    (he : s+1 = r*2) (hc : D < c*2) (hh : c ≤ D)
    (hs : Sieve.children r s D c 2 (Sieve.survives r s 2) = false)
    (ha : i.Coprime s) (ht : s*((r+s)*D-c) = i*((r+s)*2-1))
    (hd : s*D = i*2+d) (hd' : 0 < d)
    (hi : (↑(r*D:ℕ):ℤ) > (↑(r*D:ℕ)+i-↑(s*D:ℕ))*r)
    (h₀ : 0 < f.rootMultiplicity 0) (hn : (0 :: xs).Nodup)
    (hx : ∀ z ∈ xs, f.rootMultiplicity z = 2)
    (hm : ∀ z : K, z ∉ xs → f.rootMultiplicity z ≤ 1)
    (hz : entry R i (r*B-1) = 0) : Cancel f xs 2 3 := by
  have hp := g.left
  have hq := g.right
  have h₁ : 0 < r := by omega
  have h₂ : 0 < s := by omega
  let N := i+2*(r*D)+i*(r*2)+i*(s*2)+1
  have hN : i+2*(r*D) < N := by unfold N; omega
  have h₃ : i*(r*2)+(i*(s*2)+1) ≤ s*N := by
    exact le_trans (by unfold N; omega : _ ≤ N) (Nat.le_mul_of_pos_left _ h₂)
  obtain ⟨w,hw,hv⟩ := (g.table.forward N).gather g.first g.monic g.degree
    ((rootMultiplicity_pos g.monic.ne_zero).mp h₀) h₁ (by omega : i < N) hn
    (by intro z h; rw [hx z h]; decide) (by
      intro z h k
      have hl := hm _ k
      rw [show f.rootMultiplicity z = 1 by omega]
      rintro v ⟨U,V,t,hu,heq⟩
      by_contra hv
      have hh' : (c:ℤ)*↑(r*1:ℕ) ≤ ↑(r*D:ℕ) := by
        rw [mul_one,← Nat.cast_mul]
        exact_mod_cast (show c*r ≤ r*D by rw [mul_comm]; exact Nat.mul_le_mul_left _ hh)
      have h₄ := t.weight (by omega) hu hN (heq.trans_ne hv) (g.source.centered z) hh'
      rw [mul_one] at h₄
      exact (not_le_of_gt hi) h₄)
  have hsn : (s:K) ≠ 0 := Nat.cast_ne_zero.mpr h₂.ne'
  have hrn : (r:K) ≠ 0 := Nat.cast_ne_zero.mpr h₁.ne'
  have hr' : (r:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  let L := (s:K)*J/d
  have hL : L ≠ 0 := div_ne_zero (mul_ne_zero hsn g.jn) (Nat.cast_ne_zero.mpr hd'.ne')
  refine ⟨-2*((r:K)-1)^2*L/((r:K)*s^2),w,div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr')) hL)
    (mul_ne_zero hrn (pow_ne_zero 2 hsn)),hw.trans hz,?_⟩
  intro z h
  have hv' := hv _ h
  have hx' := hx _ h
  rw [hx'] at hv'
  obtain ⟨F,hf,hF⟩ := order_factor g.monic.ne_zero z
  rw [hx'] at hf
  obtain ⟨A,B,T,form,hT,hT',hdiv⟩ := (g.chart hx' hc).contribution g.first g.second
    (g.centered z) hs ha ht hd hd'
    (by rw [← he,Nat.add_sub_cancel,mul_comm s i]; ring) h₃ hf hv'
  apply (eq_div_iff (mul_ne_zero hrn (pow_ne_zero 2 hsn))).mpr
  rw [amplitude_factor hf]
  linear_combination DoubleForm.law form (by omega) he hF hT hT' hdiv

end J2.Poles.Data

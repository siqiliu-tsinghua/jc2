module

public import J2.TwoForty.Twins.Weight
public import J2.Residue.WeightCongr

/-! # Nonzero residue at a simple root on the quarter-integral branch -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Twins
open Polynomial Twin Residue

variable {K : Type*} [Field K] [CharZero K] {A B R f : Polynomial K}
    {c J u z v : K} {P Q G H : Plane K}

theorem simple (h : EndForm 2 3 1 1 A B u J) (hj : J ≠ 0) (hc : c ≠ 0)
    (hd : R.degree < 2) (hr : R.coeff 1 = 0) (hv : A ∣ C c*B-R) : False := by
  have h₀ : R.natDegree ≤ 0 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases (show 1 ≤ i by omega).eq_or_lt with hi'|hi'
    · rwa [← hi']
    exact (degree_lt_iff_coeff_zero R 2).mp hd i hi'
  have hR := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h₀)
  obtain ⟨T,hT⟩ := hv
  let d := R.coeff 0
  change R = C d at hR
  rw [hR] at hT
  have he : 2*A*derivative B-3*derivative A*B = C J := by simpa using h.eqn
  have hh : A ∣ C (c*J)+C (3*d)*derivative A := by
    refine ⟨2*C c*derivative B-3*derivative A*T,?_⟩
    rw [map_mul,map_mul,map_ofNat]
    linear_combination -C c*he-3*derivative A*hT
  have hz : C (c*J)+C (3*d)*derivative A = 0 := by
    by_contra hn
    have h₁ := natDegree_le_of_dvd hh hn
    have h₂ := natDegree_add_le (C (c*J)) (C (3*d)*derivative A)
    have h₃ := natDegree_C_mul_le (3*d) (derivative A)
    have h₄ := natDegree_derivative_le A
    rw [natDegree_C] at h₂
    have := h.da
    omega
  have h₁ := congrArg (fun p : Polynomial K => p.coeff 1) hz
  rw [coeff_add,coeff_C_mul,coeff_derivative,coeff_zero] at h₁
  have ha : A.coeff 2 ≠ 0 := by
    rw [← show A.natDegree = 2 from h.da,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun he => by have := h.da; rw [he,natDegree_zero] at this; omega)
  have hd' : d = 0 := by simpa [ha] using h₁
  apply mul_ne_zero hc hj
  apply C_injective
  simpa [hd'] using hz

variable [IsAlgClosed K] (h : Side P Q f J 5 13)
include h

theorem at_simple (hz : f.rootMultiplicity z = 1) (hg : (border G).eval z ≠ 0)
    (hv : Vanishes (center z P) (center z (G*Q)) 2 128 6) : False := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced (by decide +kernel)
    (by decide : Nat.Coprime 3 1) (by decide)
  obtain ⟨α,T,ht⟩ := path.carry
  obtain ⟨g,he,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at he
  have hf := t.endForm h' path h.first h.second (h.centered z) he (d := 2) rfl (by decide) rfl
  obtain ⟨R,hd,hr,hh⟩ := ht.leading hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero,one_mul]) (by decide) (by decide) hf.da
  rw [border_test t.ap t.bp] at hh
  exact simple hf (by norm_num [h.jn]) hg hd (by rw [hr,zero_mul]) hh

theorem mute (hz : f.rootMultiplicity z = 1) (hg : (border G).eval z = 0) :
    Silent P (G*Q) 2 1 128 6 z := by
  obtain ⟨U,V,path,_,t⟩ := (h.chart hz (by decide)).forced (by decide +kernel)
    (by decide : Nat.Coprime 3 1) (by decide)
  obtain ⟨α,T,ht⟩ := path.carry
  intro v hv
  apply ht.early hv (by decide) t.ap t.bp t.first t.second (d := 1) _ (by decide) (by decide)
  rw [pow_one]
  exact x_dvd (by rw [border_test t.ap t.bp,hg,map_zero])

theorem congr_six {w : K} (hc : ∀ t, f.rootMultiplicity t ≤ 1)
    (hv : Twin.Moment P Q G 6 v) (hw : Twin.Moment P Q H 6 w)
    (he : border G = C c * border H) : v = c*w := by
  obtain ⟨B,R,h₁,rfl⟩ := hv
  obtain ⟨D,S,h₂,rfl⟩ := hw
  exact h₁.weight_congr h₂ (i := 5) (by decide) (by decide)
    (by rw [h.first]; exact h.monic.pow _)
    (by rw [h.first,natDegree_pow,h.degree]) ((h.denominator h₁).trans h.first.symm)
    ((h.denominator h₂).trans h.first.symm) he (fun T L W ht =>
      h.quarter hc (i := 5) ⟨L,W,ht,rfl⟩ (by decide))

end J2.TwoForty.Twins

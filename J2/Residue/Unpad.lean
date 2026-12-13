module

public import J2.Residue.Lead

/-! # Removing a known power of the parameter from a local numerator -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B R : Plane K} {m N n : ℕ}

theorem entry_pad (R : Plane K) (i j n : ℕ) :
    entry (x K^n*R) (i+n) j = entry R i j := by
  rw [← slice_coeff,slice_x_pow_mul,Polynomial.coeff_X_pow_mul,slice_coeff]

theorem Piece.unpad (h : Piece P (x K^n*Q) B R m (n+N)) :
    ∃ S, Piece P Q B S m N ∧ R = x K^n*S := by
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  rw [pow_add,mul_assoc (x K^n)] at hq
  have hd : x K^n ∣ R*V+H*B := ⟨Q-x K^N*T,by linear_combination -hq⟩
  obtain ⟨S,hs⟩ := low_cancel h.low h.monic hc hd
  have hh := (dvd_add_right (dvd_mul_of_dvd_left (show x K^n ∣ R from ⟨_,hs⟩) V)).mp hd
  obtain ⟨U,hu⟩ := x_pow_cancel_left h.monic.border_ne hh
  rw [hu,hs] at hq
  rw [pow_add] at hp
  have hl := h.low
  rw [hs] at hl
  exact ⟨S,⟨h.monic,low_of_pad hl,V,U,x K^n*Z,T,hc,by rw [hp]; ring,
    mul_left_cancel₀ (pow_ne_zero n (X_ne_zero 0 : x K ≠ 0)) (by linear_combination hq)⟩,hs⟩

open Polynomial in
theorem Piece.border_of_degree {f : Polynomial K} {c : K}
    (h : Piece P Q B R m N) (hn : 0 < N) (hf : f.Monic) (hd : f.natDegree = m)
    (hc : c ≠ 0) (hp : border P = Polynomial.C c*f) : border B = f := by
  obtain ⟨V,H,Z,T,_,h₁,_⟩ := h.data
  have hb := border_of_pad h₁ hn
  rw [hp,map_mul] at hb
  have hh : border B ∣ f := by
    refine ⟨Polynomial.C c⁻¹*border V,?_⟩
    rw [mul_left_comm,← hb,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
  symm
  exact eq_of_monic_of_dvd_of_natDegree_le h.monic.border_monic hf hh
    (by rw [hd,h.monic.border_degree])

end J2.Residue

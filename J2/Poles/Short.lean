module

public import J2.Poles.EndForm
public import J2.NinetyNine.EightTerminal

/-! # A nonvanishing test for fractional terminals of ratio 2 to 3

If the first candidate coefficient vanishes, the congruence of the
terminal face forces a whole block of zero coefficients. In the range
below this violates the polynomial remainder inequality.
-/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}
    {a b m l i N : ℕ} {L v : K}

theorem Value.square_nonzero (h : Value P Q (2*m) N i v)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : Bound (inward a b) P (-((a:ℤ)*↑(2*m:ℕ))))
    (hq : Bound (inward a b) Q (-((a:ℤ)*↑(3*m:ℕ))))
    (hi : b*i+a*(2*m-1) = a*(3*m)) (hn : a*(2*m)+(a*(3*m)+1) ≤ b*N)
    (hd : (initialCol P a b (2*m)).natDegree = 2*m)
    (he : (initialCol Q a b (3*m)).natDegree = 3*m)
    (hL : L ≠ 0)
    (hj : let A := initialCol P a b (2*m)
          let B := initialCol Q a b (3*m)
          2*A*derivative B-3*derivative A*B = C L)
    (hm : 4 ≤ m) (hu : m ≤ 2*l) (hl : 3*l < 2*m) (hg : 2*m-1 ≤ m+l+b) :
    v ≠ 0 := by
  rintro rfl
  obtain ⟨B,R,hR,hb',hr⟩ := h
  have hw := hR.zoom (by omega) hb' ha hb hp hn
  have hA : initialCol P a b (2*m) ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    omega
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hw
  obtain ⟨r,u,_,hr',he',hdiv⟩ := hw.lead (Nat.lt_succ_self _) hd hA
    (by rw [mul_zero,sub_zero] : _-_*0 = x K^(a*(3*m))*_)
  refine NinetyNine.Eight.no_short_bound hm hu hl hd he hL ?_ ?_ hdiv
  · linear_combination hj
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj'
  by_cases hle : 2*m ≤ j
  · exact (degree_lt_iff_coeff_zero r _).mp hr' _ hle
  rw [he',← hi]
  by_cases hj₀ : j = 2*m-1
  · rw [hj₀,entry_zoom a hb,hr,zero_mul]
  rw [entry_zoom_zero _ hb,zero_mul]
  intro hc'
  have heq : a*j ≡ a*(2*m-1) [MOD b] := by
    apply hc'.symm.trans
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_left _ _)).mpr (by simp)).symm
  have hh := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left a (show j ≤ 2*m-1 by omega))).mp heq
  rw [← Nat.mul_sub] at hh
  have := Nat.le_of_dvd (show 0 < 2*m-1-j by omega) (hc.symm.dvd_of_dvd_mul_left hh)
  omega

end J2.Residue

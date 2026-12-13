module

public import J2.Approx.Row

/-! # A monomial Jacobian rules out a pure last error -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q S : Plane K} {J : K} {m N : ℕ} {F : ℤ}
  {g : Polynomial K}

theorem localJac_swap (E F : ℤ) (P Q : Plane K) :
    localJac E F P Q = -localJac F E Q P := by
  unfold localJac
  ring

theorem MonicY.no_power_divisor (h : MonicY S m) (hm : 0 < m) (hn : J ≠ 0)
    (hd : S ∣ C J*x K^N) : False := by
  obtain ⟨V,hv⟩ := hd
  obtain ⟨U,hu⟩ := x_pow_cancel h.border_ne
    (show x K^N ∣ S*V from ⟨C J,hv.symm.trans (mul_comm ..)⟩)
  have hh : S*U = C J := by
    apply mul_left_cancel₀ (pow_ne_zero N (X_ne_zero 0 : x K ≠ 0))
    rw [mul_left_comm,← hu,← hv,mul_comm]
  have he := congrArg border hh
  rw [map_mul,border_C] at he
  have hn' : border U ≠ 0 := fun hu => Polynomial.C_ne_zero.mpr hn
    (by rw [← he,hu,mul_zero])
  have hd' := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul h.border_ne hn',h.border_degree,Polynomial.natDegree_C] at hd'
  omega

theorem Approx.short (h : Approx P S m) (hm : 0 < m)
    (hj : localJac (↑(2*m:ℕ)) F P Q = C J*x K^N) (hn : J ≠ 0) :
    ¬x K^(2*m) ∣ P-S^2 := by
  intro hd
  obtain ⟨b,hb⟩ := h.last hd
  have hh := congrArg (localJac F (↑(2*m:ℕ)) Q) hb
  have ht : localJac F (↑(2*m:ℕ)) Q (x K^(2*m)) = 0 := by
    have he := localJac_pad (show (0:ℤ) ≤ ↑(2*m:ℕ) by omega) F Q 1
    rw [sub_zero,Int.toNat_natCast,mul_one,
      show localJac F 0 Q 1 = 0 by simp [localJac,radial],mul_zero] at he
    exact he
  rw [localJac_sub,localJac_C_mul,ht,mul_zero,sub_eq_zero] at hh
  rw [localJac_swap,hh] at hj
  rw [Nat.cast_mul,localJac_pow] at hj
  apply h.monic.no_power_divisor hm hn (N := N)
  rw [← hj]
  simp
  exact dvd_mul_of_dvd_left (dvd_mul_left S _) _

variable [CharZero K]

theorem Approx.row (h : Approx P S m) (hm : 0 < m)
    (hj : localJac (↑(2*m:ℕ)) F P Q = C J*x K^N) (hn : J ≠ 0)
    (hb : border P = g^2) (hg : g.Monic) (hd : g.natDegree = m) :
    ∃ (q : ℕ) (f : Polynomial K), ErrorRow P q f ∧ q < 2*m ∧ f.natDegree < m ∧
      q+f.natDegree ≤ 2*m := by
  have hs := h.short hm hj hn
  have he : P-S^2 ≠ 0 := fun hh => hs (by rw [hh]; exact dvd_zero _)
  obtain ⟨q,T,ht,hT⟩ := first_nonzero_row he
  have hq : 0 < q := by
    by_contra! hq
    have hh := congrArg border ht
    rw [show q = 0 by omega,pow_zero,one_mul,map_sub,map_pow,hb,
      h.monic.border_sqrt hd hg hm hb h.low,sub_self] at hh
    exact hT hh.symm
  refine ⟨q,border T,⟨hq,hT,S,T,ht,rfl⟩,?_,?_,h.first ht hT⟩
  · by_contra! hu
    exact hs (by rw [ht]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hu) _)
  · have hv := (entry_row T q _).trans_ne
      (show (border T).coeff (border T).natDegree ≠ 0 from Polynomial.leadingCoeff_ne_zero.mpr hT)
    rw [← ht] at hv
    have hw := h.low _ (mem_support_iff.mpr hv)
    rw [wt_axis,idx_right] at hw
    omega

end J2

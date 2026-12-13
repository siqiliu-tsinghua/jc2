module

public import J2.Residue.Zoom

/-! # Regularity of a numerator when the pole order of P reaches zero -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q B V H R : Plane K} {m i n N : ℕ}

theorem border_dy (P : Plane K) :
    border (pderiv 1 P) = Polynomial.derivative (border P) := by
  ext j
  rw [Polynomial.coeff_derivative,border_coeff,border_coeff]
  exact entry_dy _ 0 j

theorem border_localJac (E F : ℤ) (P Q : Plane K) :
    border (localJac E F P Q) =
      (E:Polynomial K)*border P*Polynomial.derivative (border Q) -
      Polynomial.derivative (border P)*((F:Polynomial K)*border Q) := by
  simp [localJac,radial,border_dy]

theorem localJac_x_mul (E F : ℤ) (P Q : Plane K) :
    localJac E (F+1) P (x K*Q) = x K*localJac E F P Q := by
  simpa using localJac_pad (show F ≤ F+1 by omega) E P Q

namespace Residue

theorem low_cancel (h : Low R m) (hb : MonicY B m) (hc : IsCoprime (border B) (border V))
    (hd : x K^n ∣ R*V+H*B) : x K^n ∣ R := by
  induction n generalizing R H with
  | zero => simp
  | succ n ih =>
    obtain ⟨U,hu⟩ := hd
    rw [pow_succ',mul_assoc] at hu
    have he := congrArg border hu
    simp only [map_add,map_mul,border_x,zero_mul] at he
    have hr : border R = 0 := by
      have hv : border B ∣ border R*border V := ⟨-border H,by linear_combination he⟩
      by_contra hn
      have hle := Polynomial.natDegree_le_of_dvd (hc.dvd_of_dvd_mul_right hv) hn
      rw [hb.border_degree] at hle
      exact not_lt_of_ge hle ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (low_border h))
    rw [hr,zero_mul,zero_add] at he
    have hh := (mul_eq_zero.mp he).resolve_right hb.border_ne
    obtain ⟨A,rfl⟩ := x_dvd hr
    obtain ⟨D,rfl⟩ := x_dvd hh
    have he' : x K^n ∣ A*V+D*B :=
      ⟨U,mul_left_cancel₀ (X_ne_zero 0 : x K ≠ 0) (by linear_combination hu)⟩
    have hA := ih (low_of_pad (n := 1) (by simpa using h)) he'
    rw [pow_succ']
    exact mul_dvd_mul_left _ hA

theorem Piece.cancel (h : Piece P Q B R m N) (hi : i < N) (hd : x K^(i+1) ∣ Q) :
    entry R i (m-1) = 0 := by
  obtain ⟨V,H,Z,T,hc,_,hq⟩ := h.data
  rw [hq] at hd
  have hh : x K^(i+1) ∣ R*V+H*B :=
    (dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hi) T)).mp hd
  exact x_dvd_entry (low_cancel h.low h.monic hc hh) (by omega) _

theorem numerator [CharZero K] (hp : 0 < (border P).natDegree)
    (hj : x K^n ∣ localJac 0 n P Q) : x K^n ∣ Q := by
  induction n generalizing Q with
  | zero => simp
  | succ n ih =>
    obtain ⟨Z,hz⟩ := hj
    rw [pow_succ',mul_assoc,Nat.cast_succ] at hz
    have he := congrArg border hz
    rw [border_localJac,Int.cast_zero,zero_mul,zero_mul,zero_sub,map_mul,border_x,
      zero_mul,neg_eq_zero] at he
    have hn : Polynomial.derivative (border P) ≠ 0 :=
      fun h => hp.ne' (Polynomial.derivative_eq_zero.mp h)
    have hf : (((n:ℤ)+1:ℤ):Polynomial K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    obtain ⟨V,rfl⟩ := x_dvd ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)).resolve_left hf)
    rw [localJac_x_mul] at hz
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ⟨Z,mul_left_cancel₀ (X_ne_zero 0 : x K ≠ 0) hz⟩)

theorem Piece.degree (h : Piece P Q B R m N) (hm : 0 < m) (hn : 0 < N) :
    0 < (border P).natDegree := by
  obtain ⟨V,H,Z,T,hc,hp,_⟩ := h.data
  have hne : border V ≠ 0 := by
    intro he
    obtain ⟨u,v,hq⟩ := hc
    rw [he,mul_zero,add_zero] at hq
    have hle := Polynomial.natDegree_le_of_dvd
      (show border B ∣ 1 from ⟨u,by rw [mul_comm,hq]⟩) one_ne_zero
    rw [h.monic.border_degree,Polynomial.natDegree_one] at hle
    omega
  rw [hp,map_add,map_mul,map_mul,map_pow,border_x,zero_pow hn.ne',zero_mul,add_zero,
    Polynomial.natDegree_mul h.monic.border_ne hne,h.monic.border_degree]
  omega

theorem Piece.terminal [CharZero K] (h : Piece P Q B R m N) (hm : 0 < m) (hi : i < N)
    (hr : entry R i (m-1) ≠ 0) (hj : x K^n ∣ localJac 0 n P Q) : n ≤ i := by
  by_contra! hh
  exact hr (h.cancel hi (dvd_trans (pow_dvd_pow _ hh) (numerator (h.degree hm (by omega)) hj)))

end Residue
end J2

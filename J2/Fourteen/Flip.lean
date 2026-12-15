module

public import J2.Fourteen.Mirror
public import J2.Fourteen.Levels

/-! # Recovering the forward factors from the actual monic blocks -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial IsLocalRing Good LogBlock

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

theorem reflect_linear {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    reflect n ((X+C a)^n) = (1+C a*X)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,reflect_one,pow_zero]
  | succ n ih =>
    have hd : (X+C a).natDegree ≤ 1 := by compute_degree!
    have hh : ((X+C a)^n).natDegree ≤ n := by
      simpa only [mul_one] using natDegree_pow_le_of_le n hd
    rw [pow_succ,reflect_mul _ _ hh hd,ih,reflect_add,reflect_one_X,reflect_C,pow_one,pow_succ]

theorem reflect_inside {R : Type*} [CommRing R] (a : R) (hi : i ≤ n) :
    reflect n ((X+C a)^i) = X^(n-i)*(1+C a*X)^i := by
  conv_lhs => rw [← Nat.sub_add_cancel hi,← one_mul ((X+C a)^i)]
  have hd : (X+C a).natDegree ≤ 1 := by compute_degree!
  have hh : ((X+C a)^i).natDegree ≤ i := by
    simpa only [mul_one] using natDegree_pow_le_of_le i hd
  rw [reflect_mul _ _ (F:=n-i) (by simp) hh,reflect_one,reflect_linear]

theorem cubic (hp : P.Monic) (hd : P.natDegree = 3) :
    P = X^3 + C (P.coeff 2)*X^2 + C (P.coeff 1)*X + C (P.coeff 0) := by
  have h₃ := hp.coeff_natDegree
  rw [hd] at h₃
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [hd]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h₃,map_one]
  ring

theorem reflect_cubic (hp : P.Monic) (hd : P.natDegree = 3) :
    reflect 3 P = 1+C (P.coeff 2)*X+C (P.coeff 1)*X^2+C (P.coeff 0)*X^3 := by
  have h₃ := hp.coeff_natDegree
  rw [hd] at h₃
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,hd]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,reflect_add,reflect_zero,reflect_C_mul_X_pow,
    h₃,map_one,revAt_le (by decide : 0 ≤ 3),revAt_le (by decide : 1 ≤ 3),
    revAt_le (by decide : 2 ≤ 3)]
  norm_num
  ring

theorem reflect_center (hp : P.Monic) (hd : P.natDegree = 3) (h0 : P.coeff 2 = 0) (a : O) :
    reflect 3 (taylor a P) =
      (1+C a*X)^3+C (P.coeff 1)*X^2*(1+C a*X)+C (P.coeff 0)*X^3 := by
  conv_lhs => rw [cubic hp hd,h0,map_zero,zero_mul,add_zero]
  rw [taylor_apply,add_comp,add_comp,mul_comp,pow_comp,C_comp,C_comp,X_comp,
    reflect_add,reflect_add,reflect_linear,reflect_C_mul,reflect_C]
  have hh := reflect_inside a (by decide : 1 ≤ 3)
  rw [pow_one,pow_one] at hh
  rw [hh]
  ring

theorem quintic (hp : P.Monic) (hd : P.natDegree = 5) :
    reflect 5 P = 1+C (P.coeff 4)*X+C (P.coeff 3)*X^2+C (P.coeff 2)*X^3+
      C (P.coeff 1)*X^4+C (P.coeff 0)*X^5 := by
  have h₅ := hp.coeff_natDegree
  rw [hd] at h₅
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,hd]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,reflect_add,reflect_zero,reflect_C_mul_X_pow,
    h₅,map_one,revAt_le (by decide : 0 ≤ 5),revAt_le (by decide : 1 ≤ 5),
    revAt_le (by decide : 2 ≤ 5),revAt_le (by decide : 3 ≤ 5),revAt_le (by decide : 4 ≤ 5)]
  norm_num
  ring

theorem derivative_bound [CharP (ResidueField O) 5] (he : derivative P = C d*U)
    (hi : ¬5 ∣ i) : d ∣ P.coeff i := by
  have hu := number_unit O hi
  apply hu.dvd_mul_left.mp
  rw [← LogBlock.radial_coeff,he,mul_left_comm,coeff_C_mul]
  exact dvd_mul_right ..

theorem Pure.order [CharZero K] [CharP (ResidueField O) 5] (h : Pure t d P)
    (hi : ¬5 ∣ i) : d ∣ P.coeff i := by
  obtain ⟨_,_,_,U,hU⟩ := h.factor
  exact derivative_bound hU hi

theorem Pure.forward [CharZero K] [CharP (ResidueField O) 5] {R : Type*} [CommRing R]
    (h : Pure t d P) (φ : O →+* R) (hd : φ d = 0) :
    (reflect 5 P).map φ = 1+C (φ (P.coeff 0))*X^5 := by
  have he (i : ℕ) (hi : ¬5 ∣ i) : φ (P.coeff i) = 0 := by
    obtain ⟨b,hb⟩ := h.order hi
    rw [hb,map_mul,hd,zero_mul]
  obtain ⟨hm,hp,_⟩ := h.factor
  simp only [quintic hm hp,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
    Polynomial.map_pow,map_X,map_C,he 1 (by decide),he 2 (by decide),he 3 (by decide),
    he 4 (by decide),map_zero,zero_mul,add_zero]

theorem Piece.monic {p q : E[X]} (h : Piece e p q d P) : P.Monic := by
  obtain ⟨_,_,_,_,hs⟩ := h
  exact hs.first

theorem Fixed.monic (h : Fixed i j d P) : P.Monic := Piece.monic h

theorem Fixed.size (h : Fixed i j d P) : P.natDegree = i := by
  obtain ⟨_,_,hp,_,hs⟩ := h
  rw [← hs.first.natDegree_map red,hp,natDegree_X_pow]

theorem Moving.monic (h : Moving i j d P) : P.Monic := Piece.monic h

theorem Moving.size (h : Moving i j d P) : P.natDegree = i := by
  obtain ⟨_,_,hp,_,hs⟩ := h
  rw [← hs.first.natDegree_map red,hp,natDegree_pow,natDegree_X_add_C,mul_one]

end J2.Fourteen

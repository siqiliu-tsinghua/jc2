module

public import J2.Fourteen.Scale

/-! # The first two base-five digits of the primitive -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Good

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

scoped instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

variable [CharP K 5]

theorem five (K : Type*) [Field K] [CharP K 5] : (5:K) = 0 :=
  by simpa using CharP.cast_eq_zero K 5

theorem Visible.silent (h : Visible f g l c) : derivative g = 0 := by
  have hf : f ≠ 0 := Good.ne_zero h.f0
  have h₅ : (5:K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 5
  have h₄ : (4:K[X]) ≠ 0 := by
    simpa using (show ((4:ℕ):K[X]) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff K[X] 5]; decide)
  have he := h.source
  rw [bracket_eq,GD.theta_eq] at he
  norm_num at he
  rw [h₅,zero_mul,zero_mul,zero_sub,show (25:K[X]) = 0 by linear_combination 5*h₅,
    zero_mul,mul_neg,neg_eq_zero] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left X_ne_zero)).resolve_left
    (mul_ne_zero h₄ hf)

/-- At order 25 it is necessary to cancel factors of five before reduction. -/
theorem cancel_digit [IsDomain R] [CharZero R] (φ : R →+* K) {u v : R}
    (hi : ¬25 ∣ i) (he : (i:R)*u = 25*v) : φ u = 0 := by
  by_cases h : 5 ∣ i
  · obtain ⟨n,rfl⟩ := h
    have hh : (n:R)*u = 5*v := by
      apply mul_left_cancel₀ (by norm_num : (5:R) ≠ 0)
      push_cast at he
      linear_combination he
    have hn : (n:K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K 5]
      exact fun hn => hi (Nat.mul_dvd_mul_left 5 hn)
    have hd := congrArg φ hh
    rw [map_mul,map_mul,map_natCast,map_ofNat,five,zero_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left hn
  have hn : (i:K) ≠ 0 := by rwa [Ne,CharP.cast_eq_zero_iff K 5]
  have hd := congrArg φ he
  rw [map_mul,map_mul,map_natCast,map_ofNat,show (25:K) = 0 by linear_combination 5*(five K),
    zero_mul] at hd
  exact (mul_eq_zero.mp hd).resolve_left hn

omit [CharP K 5] in
theorem Model.euler {F G L : R[X]} {s : R} (h : Model F G L s) :
    X*derivative (L*G^21) = 25*(F^4*G^20+X*derivative G*L*G^20-L*G^21) := by
  have ht := h.second
  norm_num [bracket] at ht
  rw [derivative_mul,derivative_pow,C_eq_natCast]
  norm_num
  linear_combination G^20*ht

structure Digits (f g l : K[X]) (c : K) : Prop extends Visible f g l c where
  gap : ∀ i : ℕ, ¬25 ∣ i → (l*g^21).coeff i = 0
  next : 2*(l*g^21).coeff 25 = (f^4*g^20).coeff 25

theorem Model.digits [IsDomain R] [CharZero R] (φ : R →+* K)
    {F G L : R[X]} {s : R} (h : Model F G L s)
    (v : Visible (F.map φ) (G.map φ) (L.map φ) (φ s)) :
    Digits (F.map φ) (G.map φ) (L.map φ) (φ s) := by
  have hi (i : ℕ) := congrArg (fun p => coeff p i) h.euler
  simp only [euler_coeff,show (25:R[X]) = C 25 by rw [map_ofNat],coeff_C_mul] at hi
  refine ⟨v,fun i hn => ?_,?_⟩
  · rw [← Polynomial.map_pow,← Polynomial.map_mul,coeff_map]
    exact cancel_digit φ hn (hi i)
  have hu := hi 25
  rw [Nat.cast_ofNat] at hu
  have hh := congrArg φ (mul_left_cancel₀ (by norm_num : (25:R) ≠ 0) hu)
  simp only [← coeff_map,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,map_X,← derivative_map,v.silent,mul_zero,zero_mul,
    add_zero] at hh
  rw [coeff_sub] at hh
  linear_combination hh

end J2.Fourteen

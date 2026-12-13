module

public import J2.Residue.Lead

/-!
# Finite inverse powers with cleared denominators

If P(0,Y)=f^r, approximate P^(-1/E) by S/f^(t+r/E).
Increasing t clears every denominator. The construction takes place in
the polynomial ring and controls an arbitrary requested precision.
-/

@[expose] public section
noncomputable section
namespace J2.GD
open MvPolynomial

section
variable {R : Type*} [CommRing R]

theorem first_order (a b c : R) (n : ℕ) :
    ∃ d : R, (a+b*c)^(n+1) = a^(n+1) + (↑(n+1:ℕ):R)*a^n*b*c + b^2*d := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨(↑(n+1:ℕ):R)*a^n*c^2 + d*(a+b*c),?_⟩
    rw [pow_succ,hd]
    push_cast; ring

theorem newton {n : ℕ} (hn : 0 < n) (a b c : R) (hc : (n:R)*c = 1) :
    b^2 ∣ (a+b)*(a-b*c)^n-a^(n+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨d,hd⟩ := first_order a b (-c) m
  rw [mul_neg,← sub_eq_add_neg] at hd
  refine ⟨(a+b)*d-a^m,?_⟩
  rw [hd]
  simp only [Nat.succ_eq_add_one] at hc ⊢
  linear_combination -(a+b)*a^m*b*hc

end

variable {K : Type*} [Field K] {E t r n : ℕ} {P S : Plane K} {f : Polynomial K}

structure InverseJet (E t r n : ℕ) (P S : Plane K) (f : Polynomial K) : Prop where
  origin : border P = f^r
  base : border S = f^t
  exact_mod : x K^n ∣ S^E*P-vertical f^(t*E+r)

theorem InverseJet.start (E t : ℕ) (hp : border P = f^r) :
    InverseJet E t r 1 P (vertical f^t) f := by
  refine ⟨hp,by simp,?_⟩
  rw [pow_one]
  apply x_dvd
  rw [map_sub,map_mul,map_pow,map_pow,map_pow,border_vertical,hp,pow_add,pow_mul,sub_self]

variable [CharZero K]

theorem InverseJet.double (h : InverseJet E t r n P S f) (he : 0 < E) :
    ∃ T, InverseJet E (t+(t*E+r)) r (n*2) P T f := by
  let A := vertical f^(t*E+r)
  let B := S^E*P-A
  let c : Plane K := C (E:K)⁻¹
  have hc : (E:Plane K)*c = 1 := by
    rw [← map_natCast (C : K →+* Plane K),show c = _ from rfl,← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr he.ne'),map_one]
  have hb : border B = 0 := by
    unfold B A
    rw [map_sub,map_mul,map_pow,h.base,h.origin,map_pow,border_vertical,pow_add,pow_mul,sub_self]
  refine ⟨S*(A-B*c),h.origin,?_,?_⟩
  · rw [map_mul,h.base,map_sub,map_mul,hb,zero_mul,sub_zero,pow_add]
    simp [A]
  rw [pow_mul]
  refine (pow_dvd_pow_of_dvd h.exact_mod 2).trans ?_
  have hv : A^(E+1) = vertical f^((t+(t*E+r))*E+r) := by
    unfold A
    rw [← pow_mul,show (t*E+r)*(E+1) = (t+(t*E+r))*E+r by ring]
  rw [← hv,mul_pow,mul_right_comm]
  have ht := newton he A B c hc
  rw [show A+B = S^E*P by unfold B; ring] at ht
  exact ht

theorem inverseJet (he : 0 < E) (hp : border P = f^r) (n : ℕ) :
    ∃ t S, r ≤ t ∧ InverseJet E t r (n+1) P S f := by
  induction n with
  | zero => exact ⟨r,_,le_rfl,.start E r hp⟩
  | succ n ih =>
    obtain ⟨t,S,ht,h⟩ := ih
    obtain ⟨T,hT⟩ := h.double he
    exact ⟨_,T,ht.trans (Nat.le_add_right _ _),hT.origin,hT.base,
      (pow_dvd_pow _ (by omega)).trans hT.exact_mod⟩

end J2.GD

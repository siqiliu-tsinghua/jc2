module

public import J2.Residue.Lead

/-!
# A squarefree border after a change of variable

With exterior degrees 6 and 9 the source is X^N. Below order N the
first nonzero term of Q²−P³ can occur only at a multiple of 3.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.NinetyNine.Six

variable {K : Type*} [Field K] {P Q Z : Plane K} {f : Polynomial K} {J : K} {i n N : ℕ}

structure Frame (N : ℕ) (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  sep : f.Separable
  deg : 0 < f.natDegree
  first : border P = f^2
  second : border Q = f^3
  jn : J ≠ 0
  equation : localJac 6 9 P Q = C J*x K^N

theorem Frame.initial (h : Frame N P Q f J) : x K^1 ∣ Q^2-P^3 := by
  rw [pow_one]
  exact x_dvd (by rw [map_sub,map_pow,map_pow,h.first,h.second,← pow_mul,← pow_mul]; ring)

theorem Frame.defect (h : Frame N P Q f J) (hi : i ≤ N) (he : Q^2-P^3 = x K^i*Z) :
    localJac 6 (18-i) P Z = C (2*J)*Q*x K^(N-i) := by
  have hj : localJac 6 18 P (Q^2-P^3) = C (2*J)*Q*x K^N := by
    rw [localJac_sub,show (18:ℤ) = ↑(2:ℕ)*9 by decide,localJac_pow,show (↑(2:ℕ):ℤ)*9 = ↑(3:ℕ)*6 by decide,
      localJac_pow,h.equation,show localJac 6 6 P P = 0 by unfold localJac; ring,map_mul,map_ofNat]
    norm_num; ring
  rw [he] at hj
  have ht := localJac_pad (by omega : 18-(i:ℤ) ≤ 18) 6 P Z
  rw [show (18-(18-(i:ℤ))).toNat = i by omega] at ht
  apply mul_left_cancel₀ (pow_ne_zero i (X_ne_zero 0 : x K ≠ 0))
  rw [← ht,hj,mul_left_comm _ (C _*Q),← pow_add,Nat.add_sub_cancel' hi]

theorem Frame.rel (h : Frame N P Q f J) (hi : i < N) (he : Q^2-P^3 = x K^i*Z) :
    RowRel 6 (18-i) (f^2) (border Z) := by
  have ht := congrArg border (h.defect hi.le he)
  rw [border_localJac,h.first,map_mul,map_pow border,border_x,zero_pow (by omega : N-i ≠ 0),
    mul_zero,sub_eq_zero] at ht
  unfold RowRel
  rw [ht,mul_comm]

variable [CharZero K]

theorem Frame.resonance (h : Frame N P Q f J) (hi : i < N)
    (he : Q^2-P^3 = x K^i*Z) (hn : (18:ℤ)-i = 3*n) :
    ∃ a : K, border Z = Polynomial.C a*f^n := by
  by_cases hz : border Z = 0
  · exact ⟨0,by simp [hz]⟩
  have hr : RowRel 6 (18-i) (f^2) (f^n) := by
    have h₀ : (18:ℤ)-i = n*(3:ℤ) := by omega
    rw [h₀]
    apply RowRel.pow
    simp only [RowRel,Polynomial.derivative_pow,map_natCast]
    norm_num; ring
  obtain ⟨a,_,ha⟩ := (h.rel hi he).unique hr (by decide) (pow_ne_zero _ h.sep.ne_zero)
    hz (pow_ne_zero _ h.sep.ne_zero)
  exact ⟨a,ha⟩

theorem Frame.next [IsAlgClosed K] (h : Frame N P Q f J) (hi : i < N) (hn : ¬3 ∣ i)
    (hd : x K^i ∣ Q^2-P^3) : x K^(i+1) ∣ Q^2-P^3 := by
  obtain ⟨W,hw⟩ := hd
  rw [hw,pow_succ]
  apply mul_dvd_mul_left
  apply x_dvd
  by_contra he
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f
    (by rw [Polynomial.degree_eq_natDegree h.sep.ne_zero]; simp [h.deg.ne'])
  have h₁ := (Polynomial.rootMultiplicity_pos h.sep.ne_zero).mpr hz
  have h₂ := Polynomial.rootMultiplicity_le_one_of_separable h.sep z
  have ht := (h.rel hi hw).orders (by decide) (pow_ne_zero _ h.sep.ne_zero) he
    (by rw [Polynomial.natDegree_pow]; have := h.deg; omega) z
  rw [order_pow h.sep.ne_zero,show f.rootMultiplicity z = 1 by omega] at ht
  norm_num at ht
  omega

end J2.NinetyNine.Six

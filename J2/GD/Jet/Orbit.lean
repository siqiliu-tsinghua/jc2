module

public import J2.GD.Jet.Theta
public import J2.GD.Positive.Positions

/-! # Descending the approximation at infinity to one representative per orbit -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {m n q p e k : ℕ} {f L κ : Polynomial K}

theorem reverse_expand (hp : 0 < p) (f : Polynomial K) :
    (expand K p f).reverse = expand K p f.reverse := by
  ext i
  rw [coeff_reverse,coeff_expand hp,coeff_expand hp,natDegree_expand,Nat.mul_comm f.natDegree]
  by_cases hi : p ∣ i
  · obtain ⟨j,rfl⟩ := hi
    rw [ite_eq_left (dvd_mul_right p j),Nat.mul_div_cancel_left j hp,coeff_reverse]
    rcases le_or_gt j f.natDegree with he|he
    · rw [revAt_le he,revAt_le (Nat.mul_le_mul_left _ he),← Nat.mul_sub_left_distrib,
        ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp]
    · rw [revAt_eq_self_of_lt he,revAt_eq_self_of_lt (Nat.mul_lt_mul_of_pos_left he hp),
        ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp]
  rw [ite_eq_right hi]
  apply ite_eq_right
  rcases le_or_gt i (p*f.natDegree) with he|he
  · rwa [revAt_le he,Nat.dvd_sub_iff_right he (dvd_mul_right _ _)]
  · rwa [revAt_eq_self_of_lt he]

theorem reverse_orbit (hp : 0 < p) (e : ℕ) (L : Polynomial K) :
    (X^e*expand K p L).reverse = expand K p L.reverse := by
  rw [reverse_mul_of_domain,reverse_pow,show (X:Polynomial K).reverse = 1 by
    rw [reverse,natDegree_X,reflect_one_X],one_pow,one_mul,reverse_expand hp]

theorem contract_jet (hp : 0 < p) (h : X^(p*k+1) ∣ expand K p f) :
    X^(k+1) ∣ f := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hh := X_pow_dvd_iff.mp h (p*i)
    (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hi)))
  rwa [coeff_expand hp,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp] at hh

theorem OrbitPart.jet [CharZero K] (h : OrbitPart m n p k f κ) (ho : Orbits f L p e)
    (hl : L.Monic) :
    Jet m n (k+1) L.reverse κ.reverse := by
  have hf : f.Monic := by
    rw [ho.split,Monic,leadingCoeff_mul,(monic_X_pow e).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp,hl.leadingCoeff]
  have hh := (Part.jet h hf).agree
  rw [ho.split,reverse_orbit ho.pp,show (X:Polynomial K) = X^1 by rw [pow_one],
    reverse_orbit ho.pp,← map_pow,← map_pow,← map_sub,pow_one] at hh
  exact ⟨Part.den h,reverse_origin hl,reverse_origin (h.data ho.pp).1,
    contract_jet ho.pp ((pow_dvd_pow X (by omega)).trans hh)⟩

end J2.GD

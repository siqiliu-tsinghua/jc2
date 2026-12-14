module

public import J2.GD.Positive.Theta
public import J2.Residue.ReadZoom

/-! # A common translation and a constant spectral shift at a simple mother -/

@[expose] public section
noncomputable section
namespace J2.LightJet
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K]
    {P Q U V R S H G : Plane K} {A B D F L M W : Polynomial K}
    {v z J d : K} {i m n N : ℕ}

/-- At a quadratic/cubic pair a stationary first jet is tangent to a
change of the local coordinate. The second equation covers the case
where the two derivatives have a common zero. -/
theorem tangent (ha : A.natDegree = 2) (hb : B.natDegree = 3)
    (h₁ : F*derivative B = derivative A*L)
    (h₂ : derivative A ∣ M*derivative B + F*derivative L-derivative F*L) :
    ∃ W, F = derivative A*W ∧ L = derivative B*W := by
  have hA : (derivative A).natDegree = 1 := by rw [natDegree_derivative,ha]
  have hB : (derivative B).natDegree = 2 := by rw [natDegree_derivative,hb]
  have hn : derivative A ≠ 0 := by intro h; simp [h] at hA
  have hp := (irreducible_of_degree_eq_one (by rw [degree_eq_natDegree hn,hA]; rfl)).prime
  suffices hd : derivative A ∣ F by
    obtain ⟨W,rfl⟩ := hd
    exact ⟨W,rfl,mul_left_cancel₀ hn (by linear_combination -h₁)⟩
  rcases hp.dvd_or_dvd (show derivative A ∣ F*derivative B from ⟨L,h₁⟩) with hd|⟨D,hD⟩
  · exact hd
  have hd : D.natDegree = 1 := by
    have hd : D ≠ 0 := by intro h; simp [hD,h] at hB
    rw [hD,natDegree_mul hn hd,hA] at hB
    omega
  have hL : L = F*D := by
    apply mul_left_cancel₀ hn
    rw [← h₁,hD]; ring
  have hg : derivative A ∣ F^2*derivative D := by
    rw [hL,hD,derivative_mul] at h₂
    convert dvd_sub h₂ (dvd_mul_of_dvd_right (dvd_mul_right (derivative A) D) M) using 1
    ring
  rcases hp.dvd_or_dvd hg with hh|hh
  · exact hp.dvd_of_dvd_pow hh
  have hv : derivative D ≠ 0 := by
    intro h
    rw [eq_C_of_derivative_eq_zero h,natDegree_C] at hd
    contradiction
  have := natDegree_le_of_dvd hh hv
  rw [hA,natDegree_derivative,hd] at this
  contradiction

omit [CharZero K] in
theorem value (ha : A.natDegree = 2) (hb : B.natDegree = 3) :
    ∃ d t : K, ∃ H : Polynomial K, B = (A+C d)*H+C t := by
  let H := B/A
  let R := B%A
  have hr : R.natDegree < 2 := ha ▸ natDegree_mod_lt B (show A.natDegree ≠ 0 by omega)
  have he : B = A*H+R := by rw [add_comm]; exact (EuclideanDomain.mod_add_div B A).symm
  have hh : H.natDegree = 1 := by
    have hd : (A*H).natDegree = 3 := by
      rw [eq_sub_of_add_eq he.symm,natDegree_sub_eq_left_of_natDegree_lt (by omega),hb]
    rw [natDegree_mul (by intro h; simp [h] at ha) (by intro h; simp [h] at hd)] at hd
    omega
  have hn : H.coeff 1 ≠ 0 := by
    rw [← hh,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hh)
  let d := R.coeff 1/H.coeff 1
  have h₀ : (R-C d*H).natDegree < 1 := by
    apply GD.degree_drop (by compute_degree; omega) _ (by decide)
    rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ hn,sub_self]
  obtain ⟨t,ht⟩ := natDegree_eq_zero.mp (show (R-C d*H).natDegree = 0 by omega)
  exact ⟨d,t,H,by rw [he,ht]; ring⟩

end J2.LightJet

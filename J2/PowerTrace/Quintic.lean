module

public import J2.PowerTrace.Scale
public import J2.Poles.TripleCube

/-! # The twelfth compressed coefficient in the cube quotient -/

@[expose] public section
noncomputable section
namespace J2.GD.Quint23
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {f g : K[X]} {L a : K}

def quotient (a : K) : K[X] :=
  C 1*X^0 + C (42*a^1)*X^1 + C (840*a^2)*X^2 +
      C (10416*a^3)*X^3 + C (88200*a^4)*X^4 + C (531216*a^5)*X^5 +
      C (2302272*a^6)*X^6 + C (7102080*a^7)*X^7 + C (15049152*a^8)*X^8 +
      C (20380032*a^9)*X^9 + C (15469056*a^10)*X^10 + C (5557248*a^11)*X^11 +
      C (1451520*a^12)*X^12

set_option maxHeartbeats 1100000 in
theorem compute (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 5)
    (h₀ : f.coeff 0 = 1) (g₀ : g.coeff 0 = 1)
    (hL : L ≠ 0) (ht : theta 3 2 f g = C L*X^8) :
    ∃ l, Agree 13 (g^3) (f*l) ∧ l.coeff 12 ≠ 0 := by
  obtain ⟨a,ha,f₁,f₂,f₃,g₁,g₂,g₃,g₄,g₅⟩ := normalized hf hg h₀ g₀ hL ht
  have hf' : f = C 1*X^0 + C (12*a^1)*X^1 + C (60*a^2)*X^2 +
      C (96*a^3)*X^3 := by
    ext i
    simp only [coeff_add,coeff_C_mul_X_pow]
    by_cases hi : i ≤ 3
    · interval_cases i <;> norm_num [h₀,f₁,f₂,f₃]
    simp [coeff_eq_zero_of_natDegree_lt (hf.trans_lt (not_le.mp hi)),
      show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega]
  have hg' : g = C 1*X^0 + C (18*a^1)*X^1 + C (144*a^2)*X^2 +
      C (576*a^3)*X^3 + C (1080*a^4)*X^4 + C (432*a^5)*X^5 := by
    ext i
    simp only [coeff_add,coeff_C_mul_X_pow]
    by_cases hi : i ≤ 5
    · interval_cases i <;> norm_num [g₀,g₁,g₂,g₃,g₄,g₅]
    simp [coeff_eq_zero_of_natDegree_lt (hg.trans_lt (not_le.mp hi)),
      show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
      show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega]
  refine ⟨quotient a,?_,?_⟩
  · refine ⟨C (-1741824*a^13)*X^0 +
      C (-15925248*a^14)*X^1 +
      C (-58724352*a^15)*X^2,?_⟩
    rw [hf',hg']
    simp only [quotient,map_mul,map_neg,map_ofNat,map_pow,map_one]
    ring
  simp only [quotient,coeff_add,coeff_C_mul_X_pow]
  norm_num [ha]

variable {A B R : K[X]}

theorem nonzero (hd : A.natDegree = 10) (he : B.natDegree = 15)
    (ha : ∀ i ≤ 10, ¬3 ∣ 10-i → A.coeff i = 0)
    (hb : ∀ i ≤ 15, ¬3 ∣ 15-i → B.coeff i = 0)
    (hL : L ≠ 0) (h : 2*A*derivative B-3*derivative A*B = C L)
    (hr : R.degree < 10) (hz : R.coeff 9 = 0) (hv : A ∣ B^3-R) : False := by
  have hx : A.coeff 10 ≠ 0 := by
    rw [← hd,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at hd; contradiction
  have hy : B.coeff 15 ≠ 0 := by
    rw [← he,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at he; contradiction
  obtain ⟨f,hf⟩ := reflected (by decide : 0 < 3) hd.le hx rfl ha
  obtain ⟨g,hg⟩ := reflected (by decide : 0 < 3) he.le hy rfl hb
  have ht := hf.bracket hg hx hy (by decide) hd.le he.le
    (m := 3) (n := 2) rfl (s := 8) rfl (by simpa using h)
  obtain ⟨l,hl,hn⟩ := compute (by have := hf.low; omega) (by have := hg.low; omega)
    hf.base hg.base (div_ne_zero hL (by simp [hx,hy])) ht
  exact hn (hf.residue_zero (hg.pow he.le 3) (pow_ne_zero _ hy) hd
    (by rw [natDegree_pow,he]) (by decide) (d := 12) rfl (by decide) (by decide) hr hz hv hl)

theorem exclude [IsAlgClosed K] {P Q : Plane K} (h : Chart P Q 2 3 7 3 5)
    (hv : Value P (Q^3) 10 256 48 0) : False := by
  obtain ⟨U,V,path,g,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 4 3) rfl
  have hw := hv.power_shifts (by decide) path
  have ha := g.first.column_degree t.ap t.bp t.first
  have hb := g.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hr,hs,ht⟩ := hw.power_leading (by decide) t.ap t.bp t.first t.second
    rfl (by decide) ha
  obtain ⟨J,hJ,hj⟩ := g.equation
  have hx := t.end_eqn hj (d := 1) rfl (by decide) rfl
  exact nonzero ha hb (fun _ => t.first.initial_gap t.coprime)
    (fun _ => t.second.initial_gap t.coprime) (L := 3*J) (by simp [hJ])
    (by simpa [initialCol] using hx) hr (hs.trans (zero_mul _)) ht

end J2.GD.Quint23

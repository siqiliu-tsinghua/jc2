module

public import J2.TwentyThree.Short
public import J2.TwentyThree.Remainders

/-! # Mutual divisibility of the two last monic quadratics -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial GD

variable {K : Type*} [Field K] {s m u z v : K[X]}

theorem strip {n : ℕ} (hn : u.eval 0 ≠ 0) (hd : u ∣ X^n*v) : u ∣ v := by
  obtain ⟨w,hw⟩ := hd
  obtain ⟨a,ha⟩ := (xpow_cancel (f := u) (q := n) (g := w) hn).mp
    (by rw [← hw]; exact dvd_mul_right _ _)
  refine ⟨a,mul_left_cancel₀ (pow_ne_zero n X_ne_zero) ?_⟩
  rw [hw,ha]
  ring

variable [CharZero K]

theorem Short.zunit (h : Short s m u z) : z.eval 0 ≠ 0 := by
  intro he
  have he' := congrArg (eval 0) h.second
  norm_num [he,h.unit] at he'

theorem Short.partner (h : Short s m u z) :
    ∃ v : K[X], v.natDegree ≤ 2 ∧ v.coeff 2 = 1 ∧
      z ∣ X^4+98*v^2 ∧ v ∣ X^6+27*z^3 := by
  have hu : u ∣ X^6+27*z^3 := by
    apply strip (n := 10) h.unit
    refine ⟨108*s*z^2-8*u*(9*m*z+X^8),?_⟩
    linear_combination -27*z^2*h.first-(9*m*z+X^8)*h.second
  obtain ⟨w,hw⟩ := hu
  let v : K[X] := C (28:K)⁻¹*w
  have hv : X^6+27*z^3 = 28*(u*v) := by
    rw [hw,← mul_assoc,mul_comm _ u,mul_assoc]
    unfold v
    rw [← mul_assoc (28:K[X]),← map_ofNat C 28,← map_mul,mul_inv_cancel₀ (by norm_num),
      map_one,one_mul]
  have dv : v.natDegree ≤ 2 := by
    by_cases he : v = 0
    · simp [he]
    have hn : u ≠ 0 := by intro e; simpa [e] using h.monic
    have hx := (natDegree_add_le (X^6) (27*z^3)).trans (max_le_max le_rfl natDegree_mul_le)
    rw [hv,natDegree_mul (by norm_num) (mul_ne_zero hn he),
      natDegree_mul hn he,natDegree_ofNat,natDegree_ofNat,natDegree_X_pow,
      natDegree_pow,natDegree_eq_of_le_of_coeff_ne_zero h.dn (h.monic ▸ one_ne_zero)] at hx
    have := h.dz
    omega
  refine ⟨v,dv,?_,?_,by rw [hv]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
  · have hx := congrArg (fun y : K[X] => y.coeff (3*2)) hv
    rw [coeff_add,coeff_X_pow,ite_eq_left rfl,coeff_ofNat_mul,
      coeff_pow_of_natDegree_le h.dz,h.top,coeff_ofNat_mul,show 3*2 = 4+2 by decide,
      coeff_mul_add_eq_of_natDegree_le h.dn dv,h.monic] at hx
    linear_combination -hx/28
  apply strip (n := 8) h.zunit
  refine ⟨9*m*98*v^2-27*z^2*(28*u*v+X^6),?_⟩
  linear_combination -98*v^2*h.second+(28*u*v+X^6)*hv

omit [CharZero K] in
theorem monic_two (hd : z.natDegree ≤ 2) (hc : z.coeff 2 = 1) :
    z = X^2+C (z.coeff 1)*X+C (z.coeff 0) := by
  ext i
  by_cases hi : i ≤ 2
  · interval_cases i <;> norm_num [hc,coeff_C_mul,coeff_X,coeff_X_pow]
  simp [coeff_eq_zero_of_natDegree_lt (show z.natDegree < i by omega),
    coeff_C_mul,coeff_X,coeff_C,show i ≠ 0 by omega,
    show 1 ≠ i by omega,show i ≠ 2 by omega]

omit [CharZero K] in
theorem linear_zero {a b : K} {R : K[X]} (hd : z.natDegree = 2)
    (hh : z ∣ z*R+(C a*X+C b)) : a = 0 ∧ b = 0 := by
  have hl := (dvd_add_right (dvd_mul_right z R)).mp hh
  have he : C a*X+C b = 0 := by
    by_contra hn
    have hx := (natDegree_le_of_dvd hl hn).trans ((natDegree_add_le ..).trans
      (max_le_max natDegree_mul_le le_rfl))
    rw [hd,natDegree_C,natDegree_C,natDegree_X] at hx
    omega
  constructor
  · simpa [coeff_C_mul,coeff_C] using congrArg (fun y : K[X] => y.coeff 1) he
  · simpa using congrArg (eval 0) he

theorem Short.absurd (h : Short s m u z) : False := by
  obtain ⟨v,dv,hv,hl,hr⟩ := h.partner
  have h₁ := monic_two h.dz h.top
  have h₂ := monic_two dv hv
  have d₁ := natDegree_eq_of_le_of_coeff_ne_zero h.dz (by rw [h.top]; exact one_ne_zero)
  have d₂ := natDegree_eq_of_le_of_coeff_ne_zero dv (by rw [hv]; exact one_ne_zero)
  rw [h₁] at d₁
  rw [h₂] at d₂
  rw [h₁,h₂,Ninth.division0] at hl
  rw [h₁,h₂,Ninth.division1] at hr
  obtain ⟨ha,hb⟩ := linear_zero d₁ hl
  obtain ⟨hc,hd⟩ := linear_zero d₂ hr
  have hz := Ninth.eliminate ha hb hc hd
  rw [coeff_zero_eq_eval_zero] at hz
  exact h.zunit hz

end J2.TwentyThree

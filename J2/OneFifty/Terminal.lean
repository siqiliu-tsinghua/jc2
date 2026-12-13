module

public import J2.OneFifty.Residue
public import J2.OneFifty.Cube

/-! # From the second critical slope to the terminal cube test -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {m n p N i a b : ℕ} {v : K}

theorem Residue.Value.power_leading (h : Value P (Q^p) m N i v) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (he : b*i+a*(m-1) = a*(p*n)) (hn : a*m+(a*(p*n)+1) ≤ b*N)
    (hd : (initialCol P a b m).natDegree = m) :
    ∃ R : Polynomial K, R.degree < m ∧ R.coeff (m-1) = v*(initialCol P a b m).coeff m ∧
      initialCol P a b m ∣ (initialCol Q a b n)^p - R := by
  have heq : -((a:ℤ)*↑(p*n:ℕ)) = p * -((a:ℤ)*n) := by push_cast; ring
  have hv := hq.pow p
  rw [← heq] at hv
  have hh := h.leading hm ha hb hp hv he hn hd
  have ht : initialCol (Q^p) a b (p*n) = initialCol Q a b n ^ p := by
    rw [initialCol,initialCol,heq,hq.reindex_pow,map_pow]
  rwa [ht] at hh

namespace OneFifty
open GD

variable [CharZero K] {A B R : Polynomial K} {J : K}

omit [CharZero K] in
theorem shape_of_pair (ha : A.natDegree = 6) (hb : B.natDegree = 9)
    (he : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 6 → A.coeff i = 0)
    (ho : ∀ i, i ≠ 1 → i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 9 → B.coeff i = 0)
    (hj : 2*A*derivative B-3*derivative A*B = C J) (hn : J ≠ 0) :
    Shape (unitLeading A) (unitLeading B) := by
  have ha' : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have hb' : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; contradiction
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have h₁ : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr ha')
  have h₂ : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hb')
  have h : Shape (unitLeading A) (unitLeading B) := by
    refine ⟨unit_monic ha',unit_monic hb',(unit_degree ha').trans ha,
      (unit_degree hb').trans hb,?_,?_,J*a*b,mul_ne_zero (mul_ne_zero hn h₁) h₂,?_⟩
    · intro i h₀ h₂ h₄ h₆
      rw [unitLeading,coeff_mul_C,he i h₀ h₂ h₄ h₆,zero_mul]
    · intro i h₁ h₃ h₅ h₇ h₉
      rw [unitLeading,coeff_mul_C,ho i h₁ h₃ h₅ h₇ h₉,zero_mul]
    · change 2*(A*C a)*derivative (B*C b)-3*derivative (A*C a)*(B*C b) = _
      rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
      linear_combination C a*C b*hj
  exact h

theorem normalized (ha : A.natDegree = 6) (hb : B.natDegree = 9)
    (he : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 6 → A.coeff i = 0)
    (ho : ∀ i, i ≠ 1 → i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 9 → B.coeff i = 0)
    (hj : 2*A*derivative B-3*derivative A*B = C J) (hn : J ≠ 0)
    (hr : ∀ j, 5 ≤ j → R.coeff j = 0) (hd : A ∣ B^3-R) : False := by
  have ha' : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have hb' : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; contradiction
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have h₁ : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr ha')
  have h := shape_of_pair ha hb he ho hj hn
  apply h.nonzero (R := R*C (b^3))
  · obtain ⟨T,hT⟩ := hd
    have hu : C a*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h₁,map_one]
    refine ⟨C a⁻¹*T*C (b^3),?_⟩
    change (B*C b)^3-R*C (b^3) = A*C a*(C a⁻¹*T*C (b^3))
    rw [mul_pow,← map_pow C b]
    linear_combination C (b^3)*hT - A*T*C (b^3)*hu
  · intro j hj
    rw [coeff_mul_C,hr _ hj,zero_mul]

theorem terminal (h : Chart P Q 2 3 14 7 3) (t : Tie P Q 2 3 3 9 2)
    (hv : Vanishes P (Q^3) 6 160 99) : False := by
  have ha := h.first.column_degree t.ap t.bp t.first
  have hb := h.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hr,he,hd⟩ := Value.power_leading hv (by decide) t.ap t.bp t.first t.second
    (by decide) (by decide) ha
  obtain ⟨J,hn,hj⟩ := h.equation
  have ht := congrArg border (inward_source t.first t.second hj)
  rw [border_localJac] at ht
  unfold initialCol at he hd
  norm_num at ha hb ht he hd
  refine normalized ha hb ?_ ?_ (J := (2:K)*J) ?_ (mul_ne_zero (by norm_num) hn) ?_ hd
  · intro i h₀ h₂ h₄ h₆
    by_cases hi : 6 < i
    · exact coeff_eq_zero_of_natDegree_lt (ha ▸ hi)
    apply t.first.column_gap
    omega
  · intro i h₁ h₃ h₅ h₇ h₉
    by_cases hi : 9 < i
    · exact coeff_eq_zero_of_natDegree_lt (hb ▸ hi)
    apply t.second.column_gap
    omega
  · rw [map_mul]
    linear_combination ht
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · exact he
    · exact (degree_lt_iff_coeff_zero R 6).mp hr i hi

end OneFifty
end J2

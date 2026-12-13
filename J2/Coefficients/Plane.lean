module

public import J2.Monomial

/-! # Coefficients of products and Jacobians as finite rectangular sums -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [CommRing K] {P Q : Plane K} {i j k l : ℕ}

def entry (P : Plane K) (i j : ℕ) : K := P.coeff (idx i j)

theorem idx_eq_iff : idx i j = idx k l ↔ i = k ∧ j = l := by
  constructor
  · intro he
    have h₁ := congrArg (fun d : Exponent => d 0) he
    have h₂ := congrArg (fun d : Exponent => d 1) he
    simp only [idx_left,idx_right] at h₁ h₂
    exact ⟨h₁,h₂⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem entry_add (P Q : Plane K) (i j : ℕ) :
    entry (P+Q) i j = entry P i j+entry Q i j := by simp [entry]

theorem entry_sub (P Q : Plane K) (i j : ℕ) :
    entry (P-Q) i j = entry P i j-entry Q i j := by simp [entry]

theorem entry_scale (c : K) (P : Plane K) (i j : ℕ) :
    entry (C c * P) i j = c * entry P i j := coeff_C_mul _ _ _

theorem entry_zero (h : Bound ordinary P k) (hn : k < i+j) : entry P i j = 0 := by
  by_contra he
  have hh := h _ (mem_support_iff.mpr he)
  rw [wt_ordinary,degree_pair,idx_left,idx_right] at hh
  omega

theorem entry_face {w : Weight} {a : ℤ} (h : wt w (idx i j) = a) :
    entry (face w a P) i j = entry P i j := by
  rw [entry,entry,coeff_face,ite_eq_left h]

theorem entry_monomial (c : K) (k l i j : ℕ) :
    entry (C c*(x K^k*y K^l)) i j = if k = i ∧ l = j then c else 0 := by
  have hh := monomial_pair (idx k l) c
  rw [idx_left,idx_right] at hh
  rw [entry,← hh,coeff_monomial]
  simp only [idx_eq_iff]

theorem entry_xy (k l i j : ℕ) :
    entry (x K^k*y K^l) i j = if k = i ∧ l = j then 1 else (0:K) := by
  simpa only [map_one,one_mul] using entry_monomial (1:K) k l i j

theorem entry_xy_one (k i j : ℕ) :
    entry (x K^k*y K) i j = if k = i ∧ 1 = j then 1 else (0:K) := by
  simpa only [pow_one] using entry_xy (K := K) k 1 i j

theorem entry_x (k i j : ℕ) :
    entry (x K^k) i j = if k = i ∧ 0 = j then 1 else (0:K) := by
  simpa only [pow_zero,mul_one] using entry_xy (K := K) k 0 i j

theorem entry_dx (P : Plane K) (i j : ℕ) :
    entry (pderiv 0 P) i j = entry P (i+1) j * (i+1:K) := by
  have he : idx i j + Finsupp.single 0 1 = idx (i+1) j := exp_ext (by simp) (by simp)
  rw [entry,coeff_pderiv,idx_left,he,entry]

theorem entry_dy (P : Plane K) (i j : ℕ) :
    entry (pderiv 1 P) i j = entry P i (j+1) * (j+1:K) := by
  have he : idx i j + Finsupp.single 1 1 = idx i (j+1) := exp_ext (by simp) (by simp)
  rw [entry,coeff_pderiv,idx_right,he,entry]

theorem entry_mul (P Q : Plane K) (i j : ℕ) :
    entry (P*Q) i j = ∑ k ∈ Finset.range (i+1), ∑ l ∈ Finset.range (j+1),
      entry P k l * entry Q (i-k) (j-l) := by
  rw [entry,coeff_mul]
  symm
  rw [← Finset.sum_product (f := fun d : ℕ × ℕ =>
    entry P d.1 d.2 * entry Q (i-d.1) (j-d.2))]
  apply Finset.sum_bij (fun d _ => (idx d.1 d.2,idx (i-d.1) (j-d.2)))
  · rintro ⟨k,l⟩ hd
    simp only [Finset.mem_product,Finset.mem_range] at hd
    rw [Finset.mem_antidiagonal]
    exact exp_ext (by simp; omega) (by simp; omega)
  · rintro ⟨k,l⟩ _ ⟨r,s⟩ _ he
    simp only [Prod.mk.injEq,idx_eq_iff] at he ⊢
    exact he.1
  · rintro ⟨d,e⟩ h
    rw [Finset.mem_antidiagonal] at h
    have h₁ := congrArg (fun m : Exponent => m 0) h
    have h₂ := congrArg (fun m : Exponent => m 1) h
    simp only [Finsupp.add_apply,idx_left,idx_right] at h₁ h₂
    refine ⟨(d 0,d 1),by simp; omega,?_⟩
    simp only [idx_eta,Prod.mk.injEq,true_and]
    exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
  · intro _ _; rfl

theorem entry_jac (P Q : Plane K) (i j : ℕ) :
    entry (jac P Q) i j = ∑ k ∈ Finset.range (i+1), ∑ l ∈ Finset.range (j+1),
      (entry P (k+1) l * (k+1:K) * (entry Q (i-k) (j-l+1) * (↑(j-l:ℕ)+1)) -
      entry P k (l+1) * (l+1:K) * (entry Q (i-k+1) (j-l) * (↑(i-k:ℕ)+1))) := by
  simp only [jac,entry_sub,entry_mul,entry_dx,entry_dy,Finset.sum_sub_distrib]

end J2

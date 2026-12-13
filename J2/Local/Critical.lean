module

public import J2.Local.Cut

/-! # Congruences at a terminal slope -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {r s D c k l a b d e : ℕ}
  {m : Exponent}

theorem inward_term (hm : m ∈ (front P l a b).support) :
    b*m 0 + a*m 1 = a*l := by
  have he := (mem_face_iff.mp hm).2
  rw [wt_inward,neg_inj] at he
  exact_mod_cast he

theorem inward_term_le (ha : 0 < a) (hm : m ∈ (front P l a b).support) :
    m 1 ≤ l := Nat.le_of_mul_le_mul_left
  ((Nat.le_add_left _ _).trans_eq (inward_term hm)) ha

theorem inward_congruence (hc : Nat.Coprime a b)
    (hm : m ∈ (front P l a b).support) :
    b ∣ l-m 1 := by
  apply hc.symm.dvd_of_dvd_mul_left
  rw [Nat.mul_sub,← inward_term hm,Nat.add_sub_cancel]
  exact dvd_mul_right _ _

theorem Starts.front_height (h : Starts P l) (ha : 0 < a) (b : ℕ) :
    Top (axis 1) (front P l a b) l := by
  apply top_of_mem _ h.base (by simp)
  intro m hm
  rw [wt_axis]
  exact Int.ofNat_le.mpr (inward_term_le ha hm)

theorem front_need (hc : Nat.Coprime a b) (hn : ¬b ∣ l) :
    Bound (-axis 1) (front P l a b) (-1) := by
  intro m hm
  have h := inward_congruence hc hm
  have he : m 1 ≠ 0 := fun hh => hn (by simpa [hh] using h)
  rw [wt_neg,wt_axis]
  omega

theorem Cut.critical_eq (u : Cut r s D c k a b d e) (he : e = (r+s)*d)
    (hle : c ≤ (r+s)*D) (hk : 0 < (r+s)*k) :
    b*((r+s)*D-c) = a*((r+s)*k-1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul,Nat.cast_mul (m := a),Nat.cast_sub hle,
    Nat.cast_sub (by omega : 1 ≤ (r+s)*k)]
  have h₁ := u.weight_int
  have h₂ := u.source_int
  have h₃ := congrArg (Nat.cast : ℕ → ℤ) he
  push_cast at h₃ ⊢
  linear_combination -h₃ - ((r:ℤ)+s)*h₁ + h₂

theorem Chart.critical (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (he : e = (r+s)*d) :
    b ∣ r ∨ b ∣ s := by
  have hn := Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp
  have hdiv : b ∣ (r+s)*k-1 := u.coprime.symm.dvd_of_dvd_mul_left
    ⟨_,(u.critical_eq he h.bound hn).symm⟩
  have hco : Nat.Coprime b k :=
    Nat.Coprime.of_dvd_left hdiv (Nat.Coprime.of_dvd_right (dvd_mul_left k (r+s))
      ((Nat.coprime_self_sub_left (by omega : 1 ≤ (r+s)*k)).mpr (Nat.coprime_one_left _)))
  by_contra! hno
  have hP := front_need (P := P) u.coprime
    (show ¬b ∣ r*k from mt hco.dvd_of_dvd_mul_right hno.1)
  have hQ := front_need (P := Q) u.coprime
    (show ¬b ∣ s*k from mt hco.dvd_of_dvd_mul_right hno.2)
  obtain ⟨J,hJ,hj⟩ := h.front_critical t u he
  have hb := hP.localJac hQ (↑(r*D : ℕ)) (↑(s*D : ℕ))
  rw [hj] at hb
  have hfalse := (top_C_X_pow _ hJ _).le hb
  simp [axis] at hfalse

end J2

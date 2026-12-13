module

public import J2.GD.Positive.Clock

/-! # The positive clock can be tested on the distinct roots of f -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {f g S : Polynomial K} {m n D : ℕ} {a b c : K}

omit [CharZero K] in
theorem clock_of_low (hm : 0 < m) (hn : 0 < n) (hf : f ≠ 0) (hc : c ≠ 0)
    (hl : (theta m n f S-X*(C c*f)).natDegree < f.natDegree)
    (hr : ∀ z : K, f.IsRoot z → S.IsRoot z) : Clock m n f S c := by
  rw [clock_equation hm hn hf hc,← sub_eq_zero]
  by_contra hne
  apply hl.not_ge
  apply natDegree_le_of_dvd _ hne
  have hd : f ∣ derivative f*S :=
    (rad_log hf).trans (mul_dvd_mul_left _ (rad_dvd hf hr))
  rw [theta_eq,← mul_sub,mul_comm ((m:Polynomial K)*S) (derivative f),mul_left_comm (derivative f)]
  exact dvd_mul_of_dvd_right (dvd_sub (dvd_sub (dvd_mul_of_dvd_right hd _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)) (dvd_mul_left _ _)) _

theorem Part.roots_iff (h : Part m n D f g) (hz : Centered f)
    (hm : 0 < m) (hc : c ≠ 0) (ha : a*((m:K)*f.natDegree-n) = c) (b : K) :
    Clock m n f (C a*X+C b*g) c ↔ ∀ z : K, f.IsRoot z → (C a*X+C b*g).IsRoot z := by
  constructor
  · exact fun he _ ht => (he.at_root ht).1
  · have hf : f ≠ 0 := by
      have := h.low
      intro h₀; rw [h₀,natDegree_zero] at this; omega
    apply clock_of_low hm h.den hf hc
    rw [theta_combination g b ha]
    exact h.low_combination hz a b

theorem Part.positions (h : Part m n D f g) (hz : Centered f)
    (hm : 0 < m) (hc : c ≠ 0) (ha : a*((m:K)*f.natDegree-n) = c) :
    (∃ S, Clock m n f S c) ↔ ∃ b : K, ∀ z : K, f.IsRoot z → a*z+b*g.eval z = 0 := by
  have he (z b : K) : (C a*X+C b*g).IsRoot z ↔ a*z+b*g.eval z = 0 := by
    rw [IsRoot,eval_add,eval_mul,eval_mul,eval_X,eval_C,eval_C]
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨b,rfl⟩ := h.form hz hS ha
    exact ⟨b,fun z h₁ => (he z b).mp ((hS.at_root h₁).1)⟩
  · rintro ⟨b,hb⟩
    exact ⟨_,(h.roots_iff hz hm hc ha b).mpr (fun z h₁ => (he z b).mpr (hb z h₁))⟩

end J2.GD

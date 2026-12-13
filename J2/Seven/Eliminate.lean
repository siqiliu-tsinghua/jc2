module

public import J2.Seven.Equations

/-!
# Elimination in the moment equations

Reverse the three polynomials of degrees 4, 3, 2 and translate the
new variable to the right by b/a. Clearing denominators gives a
polynomial identity over the coefficient ring. No condition at a zero
of the moment a is required.
-/

@[expose] public section
namespace J2.Seven

variable {R : Type*} [CommRing R] {H p m r s a b l d z q : R}

def det (a b l : R) := a*l-b^2

structure Centered (H P Q U V D k A Z : R) : Prop where
  third : H*(2*D-U) = 0
  fourth : 2*D*P+H^2*k^2-H*V-P*U = 0
  fifth : 6*D*H*k+6*D*Q-6*H*k*U-3*P*V-3*Q*U = H*A
  sixth : 3*D^2-6*H*k*V-3*Q*V = A*P-Z

theorem Equations.translate (h : Equations H p m r s a b l d z q) :
    Centered H (a*p+4*H*b) (a^2*m+3*a*p*b+6*H*b^2)
      (a^3*r+2*a^2*m*b+3*a*p*b^2+4*H*b^3)
      (a^4*s+a^3*r*b+a^2*m*b^2+a*p*b^3+H*b^4)
      (a^2*d+a*t₂ H p m a b l*b+t₁ H p a b*b^2+H*b^3)
      (det a b l) (a^6) (a^4*z) := by
  obtain ⟨h₃,h₄,h₅,h₆,_⟩ := h
  unfold det t₂ t₁
  simp only [t₁,t₂,l₁,l₂] at h₃ h₄ h₅ h₆
  constructor
  · linear_combination a*h₃
  · linear_combination 3*a*b*h₃+a^2*h₄
  · linear_combination 9*a*b^2*h₃+6*a^2*b*h₄+a^3*h₅
  · linear_combination 3*a*b^3*h₃+3*a^2*b^2*h₄+a^3*b*h₅+a^4*h₆

variable [IsDomain R]

theorem Centered.solve {P Q U V D k A Z : R} (h : Centered H P Q U V D k A Z)
    (hh : H ≠ 0) :
    k ∣ A ∧ 3*(D+k*P)^2 = 3*k^2*H*(Q+2*H*k)-Z := by
  obtain ⟨h₃,h₄,h₅,h₆⟩ := h
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left hh)
  rw [← hu] at h₄ h₅
  have hv : V = H*k^2 := by
    apply mul_left_cancel₀ hh
    linear_combination -h₄
  rw [hv] at h₅ h₆
  have ha : A = k*(-6*D-3*k*P) := by
    apply mul_left_cancel₀ hh
    linear_combination -h₅
  refine ⟨⟨_,ha⟩,?_⟩
  linear_combination h₆ + P*ha

theorem Equations.eliminate (h : Equations H p m r s a b l d z q) (hh : H ≠ 0) :
    ∃ G W k : R, q = a*G ∧ a ∣ G+3*H*k ∧ k ∣ a^6 ∧
      3*W^2 = 3*k^2*H*(G-H*k)-a^4*z := by
  obtain ⟨hk,hw⟩ := h.translate.solve hh
  refine ⟨moment H p m a b l,
    a^2*d+a*t₂ H p m a b l*b+t₁ H p a b*b^2+H*b^3+det a b l*(a*p+4*H*b),
    det a b l,h.seventh,⟨m*a+3*p*b+6*H*l,?_⟩,hk,?_⟩
  · unfold moment det
    ring
  · rw [show moment H p m a b l - H*det a b l =
      a^2*m+3*a*p*b+6*H*b^2+2*H*det a b l by unfold moment det; ring]
    exact hw

end J2.Seven

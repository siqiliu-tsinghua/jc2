module

public import J2.Five357.Support

/-! # Quadratic inversion using the two exterior bounds -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue

variable {K : Type*} [Field K] {P A : Plane K} {E r : ℕ} {δ : K}

/-- Homogeneous and affine versions of the quadratic at infinity. -/
def quad (δ : K) := y K*(y K-C δ*x K)
def disc (δ : K) := y K*(y K-C δ)
def line (K : Type*) [Field K] := subst (x K) (x K*y K)
def push (δ : K) := subst (x K*disc δ) (y K)

theorem line_quad (δ : K) : line K (quad δ) = x K^2 * disc δ := by
  simp only [line,quad,disc,map_mul,map_sub,subst_y,subst_C,subst_x]
  ring

theorem line_injective : Function.Injective (line K) := by
  intro P Q he
  have hh : zoom 1 1 P = zoom 1 1 Q := by simpa [zoom,line] using he
  apply MvPolynomial.ext
  intro t
  rw [← idx_eta t,← entry,← entry]
  rw [← entry_zoom 1 (by decide : 0 < 1),← entry_zoom 1 (by decide : 0 < 1) Q,hh]

/-- In homogeneous coordinates the identity expresses
`A(x,y) = quad(x,y)^E P(x/quad(x,y), y/quad(x,y))`. -/
def Pull (E : ℕ) (δ : K) (P A : Plane K) : Prop :=
  disc δ^E * line K A = push δ (invert 1 (2*E) P)

private theorem undo (h : Bound (axis 1) P E)
    (l : Bound (inward 1 1) P (-↑E)) (δ : K) :
    ∃ A : Plane K, (y K-C δ)^E * line K A =
      subst (x K*(y K-C δ)) (y K-C δ) P := by
  let W := y K-C δ
  refine ⟨∑ m ∈ P.support, C (P.coeff m)*x K^(E-m 1)*
    (y K-C δ*x K)^(m 0+m 1-E),?_⟩
  conv_rhs => rw [P.as_sum]
  rw [map_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hi := h _ hm
  have hl := l _ hm
  rw [wt_axis] at hi
  rw [wt_inward] at hl
  have ha : E-m 1+(m 0+m 1-E) = m 0 := by omega
  have hb : E+(m 0+m 1-E) = m 0+m 1 := by omega
  simp only [line,monomial_pair,map_mul,map_sub,map_pow,subst_C,subst_x,subst_y]
  rw [show x K*y K-C δ*x K = x K*W by unfold W; ring,mul_pow,mul_pow]
  change W^E * (_ * _) = _ * (_ * W^m 1)
  rw [show W^E * (C (P.coeff m)*x K^(E-m 1)*
        (x K^(m 0+m 1-E)*W^(m 0+m 1-E))) =
      C (P.coeff m)*x K^(E-m 1+(m 0+m 1-E))*W^(E+(m 0+m 1-E)) by
        rw [pow_add,pow_add]; ring,ha,hb,pow_add]
  ring

open TwoTen.Ten in
theorem pull (h : Box P E r δ) : ∃ A, Pull E δ P A := by
  have ht : Bound (axis 1) (center δ (middle E P)) E :=
    h.height.subst (bound_x _ _) ((bound_y _ _).add ((bound_C _ _).mono (by decide)))
  obtain ⟨A,ha⟩ := undo ht h.low δ
  rw [center,subst_subst,map_add,subst_y,subst_C,sub_add_cancel,subst_x] at ha
  have hh := congrArg (subst (x K*(y K-C δ)) (y K)) h.identity
  rw [map_mul,map_pow,subst_y,subst_subst,map_mul,subst_x,subst_y,
    show x K*(y K-C δ)*y K = x K*disc δ by unfold disc; ring] at hh
  exact ⟨A,by rw [Pull,← show y K*(y K-C δ) = disc δ from rfl,mul_pow,mul_assoc,ha]; exact hh⟩

end J2.Five357

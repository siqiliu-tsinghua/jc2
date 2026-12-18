module

public import J2.Triple364.Row1
public import J2.Triple364.Row3
public import J2.Triple364.Row5
public import J2.Triple364.Row7
public import J2.Triple364.Row9
public import J2.Triple364.Row11
public import J2.Triple364.Row13
public import J2.Triple364.Row15
public import J2.Triple364.Row17
public import J2.Triple364.Row19
public import J2.Path.Witness

/-! # Exclusion of the degree 364 triple at ratio 5 to 7 -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}
variable {g F G U₀ V₀ : K[X]} {a₀ b₀ c₀ d₀ v₀ : K}

theorem full (hm : m < 21) (ho : m%2 = 1) : Full m := by
  rcases (show m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 ∨ m = 17 ∨ m = 19 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact full1
  · exact full3
  · exact full5
  · exact full7
  · exact full9
  · exact full11
  · exact full13
  · exact full15
  · exact full17
  · exact full19

variable [CharZero K]

theorem Frame.rows (h : Frame P Q a₀ b₀ c₀ d₀ v₀) (hr : Root P Q u t)
    (hm : m < 21) (ho : m%2 = 1) : coeffX P m = 0 ∧ coeffX Q m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have he : EvenTo m (coeffX P) := fun i hi hi' => (ih i hi (by omega) hi').1
    have hf : EvenTo m (coeffX Q) := fun i hi hi' => (ih i hi (by omega) hi').2
    have hh : Layer m t (vector P Q u m) :=
      ⟨hr.equation,h.off he u,h.matrix hr he hf ho hm⟩
    have hz := full hm ho hh
    constructor
    · ext i
      rw [coeff_zero]
      by_cases hi : i < 5
      · have hs := hz i (by omega)
        rw [vector,ite_eq_left hi] at hs
        exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hr.unit)
      exact h.left.off (by omega)
    ext i
    rw [coeff_zero]
    by_cases hi : i < 7
    · have hs := hz (i+5) (by omega)
      rw [vector,ite_eq_right (by omega),Nat.add_sub_cancel] at hs
      exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hr.unit)
    exact h.right.off (by omega)

theorem Frame.impossible (h : Frame P Q a₀ b₀ c₀ d₀ v₀) : False := by
  obtain ⟨u,t,hr⟩ := h.root
  have he : EvenTo 21 (coeffX P) := fun i hi hi' => (h.rows hr hi hi').1
  have hf : EvenTo 21 (coeffX Q) := fun i hi hi' => (h.rows hr hi hi').2
  have hj := first he hf (by decide)
  simp only [h.jac,source,coeffX_add,coeffX_x_vertical] at hj
  have hv := congrArg (fun f => coeff f 0) hj
  have h₁ : (border P).coeff 0 = 0 := by rw [← coeffX_zero,h.left.off (by decide)]
  have h₂ : (border P).coeff 1 = 0 := by rw [← coeffX_zero,h.left.off (by decide)]
  have h₃ : (border Q).coeff 0 = 0 := by rw [← coeffX_zero,h.right.off (by decide)]
  have h₄ : (border Q).coeff 1 = 0 := by rw [← coeffX_zero,h.right.off (by decide)]
  apply h.tail
  simpa [coeff_derivative,h₁,h₂,h₃,h₄] using hv

theorem exclude [IsAlgClosed K]
    (g : Routed P Q H z 5 7 39 13 39 13 13 4 13 9 3 ⟨39,13,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := frame g.toBranch
  exact h.impossible

end J2.Triple364

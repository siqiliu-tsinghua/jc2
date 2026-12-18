module

public import J2.Triple364.Parameter

/-! # Homogeneous reconstruction of the angular coefficients -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}
variable {g F G U₀ V₀ : K[X]} {a₀ b₀ c₀ d₀ v₀ : K}

open Check.Horner

structure Root (P Q : Plane K) (a t : K) : Prop where
  unit : a ≠ 0
  scale : (border P).coeff 4 = a
  equation : val t modulus = 0
  first : ∀ i, 125*(border P).coeff i*a^i = a^5*val t (left i)
  second : ∀ i, 125*(border Q).coeff i*a^i = a^7*val t (right i)

private theorem rescale [CharZero K] {c a y : K} (ha : a ≠ 0)
    (ht : 125*(c/a^m) = y) (he : n = m+i) : 125*c*a^i = a^n*y := by
  rw [he,← ht,pow_add]
  field_simp

theorem Frame.root [CharZero K] (h : Frame P Q a₀ b₀ c₀ d₀ v₀) : ∃ a t, Root P Q a t := by
  let a := (border P).coeff 4
  let t := (border P).coeff 3/a^2
  obtain ⟨hh,h₂,h₆,h₅,h₄,h₃⟩ := solve h.corner.normalize
  have ha : a ≠ 0 := h.corner.first
  refine ⟨a,t,ha,rfl,hh,?_,?_⟩
  · intro i
    rcases (show i < 2 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ 5 < i by omega) with
      hl|rfl|rfl|rfl|rfl|hh
    · have hz : Triple364.left i = [] := by interval_cases i <;> rfl
      rw [← coeffX_zero,h.left.off (by omega),hz,val]
      ring
    · exact rescale ha h₂ rfl
    · refine rescale ha (m := 2) ?_ rfl
      norm_num [Triple364.left,val,t]
      ring
    · norm_num [Triple364.left,val]
      unfold a
      ring
    · rw [h.left.top]
      norm_num [Triple364.left,val]
      ring
    have hz : Triple364.left i = [] := by obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hh; rfl
    rw [← coeffX_zero,h.left.off (by omega),hz,val]
    ring
  intro i
  rcases (show i < 3 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ 7 < i by omega) with
    hl|rfl|rfl|rfl|rfl|rfl|hh
  · have hz : Triple364.right i = [] := by interval_cases i <;> rfl
    rw [← coeffX_zero,h.right.off (by omega),hz,val]
    ring
  · exact rescale ha h₃ rfl
  · exact rescale ha h₄ rfl
  · exact rescale ha h₅ rfl
  · exact rescale ha (m := 1) (by simpa using h₆) rfl
  · rw [h.right.top]
    norm_num [Triple364.right,val]
    ring
  have hz : Triple364.right i = [] := by obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hh; rfl
  rw [← coeffX_zero,h.right.off (by omega),hz,val]
  ring

end J2.Triple364

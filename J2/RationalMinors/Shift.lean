module

public import J2.RationalMinors.Extreme
public import J2.MomentLimit.Clear
public import J2.Minors.Allocation

/-! # Polynomial translation preserves the first two principal minors -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

theorem mult (t : Hankel.Read P Q B m N f) (p : K[X]) :
    Hankel.Read P (along p*Q) B m N (p*f) := by
  obtain ⟨R,t,rfl⟩ := t
  refine ⟨along p*R,?_,slice_along_mul ..⟩
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := t.data
  refine ⟨t.monic,((along_bound p).mul t.low).mono (by omega),V,along p*H,Z,along p*T,hc,hp,?_⟩
  linear_combination along p*hq

theorem moved (t : Hankel.Read P Q B m N f) (hm : 0 < m) (p : K[X]) :
    Hankel.Read (translateY p P) (translateY p Q) (translateY p B) m N f := by
  obtain ⟨R,t,rfl⟩ := t
  have hr : Bound (axis 1) R (↑(m-1:ℕ)) := t.low.mono (by omega)
  exact ⟨_,MomentLimit.move_piece t p,hr.translateY_top _⟩

theorem one (M : ℕ → K[X]) : (principal M 1).det = M 0 := Matrix.det_fin_one _

theorem two (M : ℕ → K[X]) : (principal M 2).det = M 0*M 2-M 1*M 1 := Matrix.det_fin_two _

/-- Under a polynomial translation, both principal minors of the first
three moments stay unchanged, including all their coefficients. -/
theorem shift (t : Table P Q B m N 1 M) (hm : 0 < m) (p : K[X]) :
    ∃ L, Table (translateY p P) (translateY p Q) (translateY p B) m N 1 L ∧
      ∀ h, 1 ≤ h → h ≤ 2 → (principal L h).det = (principal M h).det := by
  have h₀ : Hankel.Read P Q B m N (M 0) := by simpa using t 0 (by decide)
  have h₁ : Hankel.Read P (y K*Q) B m N (M 1) := by simpa using t 1 (by decide)
  have h₂ : Hankel.Read P (y K*(y K*Q)) B m N (M 2) := by
    simpa only [pow_two,mul_assoc] using t 2 (by decide)
  have hz := moved h₀ hm p
  have ho := moved h₁ hm p
  have ht := moved h₂ hm p
  have hu := ho.add (mult hz (-p))
  have hv := ht.add (mult (ho.add hu) (-p))
  let L (i : ℕ) := if i = 0 then M 0 else if i = 1 then M 1 + -p*M 0
    else M 2 + -p*(M 1+(M 1 + -p*M 0))
  refine ⟨L,?_,?_⟩
  · intro j hj
    interval_cases j
    · rw [pow_zero,one_mul]; exact hz
    · rw [pow_one]
      convert hu using 2
      simp only [map_mul,translateY,subst_y,map_neg]
      ring
      rfl
    convert hv using 2
    simp only [map_mul,translateY,subst_y,map_neg]
    ring
    rfl
  intro h hl hh
  interval_cases h
  · rw [one,one]; rfl
  rw [two,two]
  norm_num [L]
  ring

end J2.RationalMinors

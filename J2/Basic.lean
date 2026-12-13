module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # The polynomial plane and the bounded Jacobian conjecture

A map acts by substitution on the polynomial algebra. We express invertibility
both by two polynomial compositions and by an algebra automorphism.
-/

@[expose] public section

noncomputable section
open MvPolynomial Function

namespace J2

abbrev Plane (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K

variable {K : Type*} [CommRing K]

abbrev x (K : Type*) [CommRing K] : Plane K := X 0
abbrev y (K : Type*) [CommRing K] : Plane K := X 1

/-- Substitution into a pair of polynomials, in pullback order. -/
def subst (P Q : Plane K) : Plane K →ₐ[K] Plane K :=
  aeval (fun i : Fin 2 => if i = 0 then P else Q)

@[simp] theorem subst_x (P Q : Plane K) : subst P Q (x K) = P := by
  simp [subst, x]

@[simp] theorem subst_y (P Q : Plane K) : subst P Q (y K) = Q := by
  simp [subst, y]

@[simp] theorem subst_C (P Q : Plane K) (a : K) : subst P Q (C a) = C a :=
  aeval_C _ _

theorem hom_ext {f g : Plane K →ₐ[K] Plane K}
    (hx : f (x K) = g (x K)) (hy : f (y K) = g (y K)) : f = g := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem subst_of_hom (f : Plane K →ₐ[K] Plane K) :
    subst (f (x K)) (f (y K)) = f :=
  hom_ext (subst_x _ _) (subst_y _ _)

@[simp] theorem subst_id (P : Plane K) : subst (x K) (y K) P = P :=
  DFunLike.congr_fun (subst_of_hom (AlgHom.id K (Plane K))) P

theorem subst_comp (P Q U V : Plane K) :
    (subst P Q).comp (subst U V) = subst (subst P Q U) (subst P Q V) := by
  apply hom_ext <;> simp

theorem subst_subst (P Q U V F : Plane K) :
    subst P Q (subst U V F) = subst (subst P Q U) (subst P Q V) F :=
  DFunLike.congr_fun (subst_comp P Q U V) F

/-- Polynomial automorphism, without any pointwise bijectivity criterion. -/
def IsAuto (P Q : Plane K) : Prop := Bijective (subst P Q)

theorem isAuto_iff_equiv (P Q : Plane K) :
    IsAuto P Q ↔ ∃ e : Plane K ≃ₐ[K] Plane K, e (x K) = P ∧ e (y K) = Q := by
  constructor
  · intro h
    exact ⟨AlgEquiv.ofBijective (subst P Q) h, subst_x _ _, subst_y _ _⟩
  · rintro ⟨e, rfl, rfl⟩
    unfold IsAuto
    change Bijective (subst (e.toAlgHom (x K)) (e.toAlgHom (y K)))
    rw [subst_of_hom e.toAlgHom]
    exact e.bijective

theorem isAuto_iff_inverse (P Q : Plane K) :
    IsAuto P Q ↔ ∃ U V : Plane K,
      subst P Q U = x K ∧ subst P Q V = y K ∧
      subst U V P = x K ∧ subst U V Q = y K := by
  constructor
  · intro h
    let e := AlgEquiv.ofBijective (subst P Q) h
    refine ⟨e.symm (x K), e.symm (y K), e.apply_symm_apply _, e.apply_symm_apply _, ?_, ?_⟩
    · change subst (e.symm.toAlgHom (x K)) (e.symm.toAlgHom (y K)) P = x K
      rw [subst_of_hom]
      exact (congrArg e.symm (subst_x P Q).symm).trans (e.symm_apply_apply _)
    · change subst (e.symm.toAlgHom (x K)) (e.symm.toAlgHom (y K)) Q = y K
      rw [subst_of_hom]
      exact (congrArg e.symm (subst_y P Q).symm).trans (e.symm_apply_apply _)
  · rintro ⟨U, V, hU, hV, hP, hQ⟩
    have l : LeftInverse (subst U V) (subst P Q) := fun F => by
      rw [subst_subst, hP, hQ, subst_id]
    have r : RightInverse (subst U V) (subst P Q) := fun F => by
      rw [subst_subst, hU, hV, subst_id]
    exact ⟨l.injective, r.surjective⟩

theorem isAuto_id : IsAuto (x K) (y K) :=
  (isAuto_iff_equiv _ _).2 ⟨AlgEquiv.refl, rfl, rfl⟩

theorem IsAuto.comp {P Q U V : Plane K} (h : IsAuto P Q) (k : IsAuto U V) :
    IsAuto (subst P Q U) (subst P Q V) := by
  unfold IsAuto
  rw [← subst_comp]
  change Bijective (subst P Q ∘ subst U V)
  exact Bijective.comp h k

/-- The formal Jacobian bracket, with the orientation of §1.1. -/
def jac (P Q : Plane K) : Plane K :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

def Keller (P Q : Plane K) : Prop := ∃ c : K, c ≠ 0 ∧ jac P Q = C c

/-- The bound is on the larger of the two total degrees. -/
def JC₂ (d : ℕ) (K : Type*) [CommRing K] : Prop :=
  ∀ P Q : Plane K, max P.totalDegree Q.totalDegree ≤ d → Keller P Q → IsAuto P Q

theorem JC₂.mono {m n : ℕ} (h : JC₂ n K) (hm : m ≤ n) : JC₂ m K :=
  fun P Q hdeg => h P Q (hdeg.trans hm)

end J2

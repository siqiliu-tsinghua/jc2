module

public import J2.ThreeEightyNine.TwoRank

/-! # The numerator modulo the square of the cubic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {d e : K} {M F L H : K[X]} {B D : Plane K} {l r : ℕ}

variable {W : K[X]}

/-- The low remainder is a quotient with a single linear denominator.
The identity also retains the derivative at a coincident root. -/
structure ShortJet (F N : K[X]) (b a : K) (V E : K[X]) : Prop where
  ne : a ≠ 0
  degree : E.natDegree ≤ 2
  identity : (X-C b)*V = C a*F^2+E
  lift : F^2 ∣ N-V

theorem Three.short_jet (g : Three P Q R T f J 2 3) (h : Mother f F L W u) :
    ∃ (b a : K) (V E : K[X]), ShortJet F (numer T F 1) b a V E := by
  obtain ⟨w,hw⟩ := g.shifted h
  let ν := (row T 4).comp (LinearMap.mul K K[X] (F^2))
  let ρ := ν.comp (LinearMap.mul K K[X] (X-C w))
  let V := Moment.numerator ν (F^2)
  let E := Moment.numerator ρ (F^2)
  have hd : E.natDegree ≤ 2 := by
    refine Moment.numerator_degree ρ _ (s:=3) ?_ ?_
    · rw [natDegree_pow,h.three]
    intro j hj
    change row T 4 (F^2*((X-C w)*X^j)) = 0
    rw [← mul_assoc,hw j hj]
  have hv : numer T F 1 = F^2 * Moment.numerator (row T 4) (F^2) + V := by
    rw [numer,show 1+3*1 = 2+2 by decide,pow_add,Moment.numerator_mul]
  have ht : ν (F^2) = 0 := by
    change row T 4 (F^2*F^2) = 0
    rw [← pow_add]
    simpa using g.full_denominator h (r:=1) (by decide) 1
  have hi : (X-C w)*V = C (ν 1)*F^2+E := by
    have h₁ : Moment.numerator ν 1 = 0 := by
      rw [← pow_zero (X:K[X]),Moment.numerator,Moment.functional_pow]
      rfl
    have h₂ : Moment.numerator ν (X-C w) = C (ν 1) := by
      simpa only [h₁,mul_zero,zero_add,mul_one] using Moment.numerator_linear ν w 1
    rw [show (X-C w)*V = Moment.numerator ν ((X-C w)*F^2) by
      rw [Moment.numerator_linear,ht,map_zero,add_zero],
      mul_comm (X-C w) (F^2),Moment.numerator_mul,h₂,mul_comm (F^2)]
  refine ⟨w,ν 1,V,E,?_,hd,hi,by rw [hv,add_sub_cancel_right]; exact dvd_mul_right _ _⟩
  intro ha
  rw [ha,map_zero,zero_mul,zero_add] at hi
  have hV : V.natDegree ≤ 1 := by
    by_cases hh : V = 0
    · simp [hh]
    rw [← hi,natDegree_mul (X_sub_C_ne_zero _) hh,natDegree_X_sub_C] at hd
    omega
  apply g.no_affine h hV
  intro z hz
  have hf := h.root hz
  simp [hv,derivative_mul,derivative_pow,hf]

end J2.ThreeEightyNine.Eights

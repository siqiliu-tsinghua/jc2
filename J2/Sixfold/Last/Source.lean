module

public import J2.Sixfold.Last.Shape
public import J2.Sixfold.Last.Regular

/-! # The two nonzero coefficients of the transformed source -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Last
open MvPolynomial TwoRoots Cover OneForty

variable {K : Type*} [Field K] {P Q : Plane K} {a t u c d J : K} {e : ℕ}

theorem of_source (h₁ : Shape P 2) (h₂ : Shape Q 3) (t c d A B : K) (hA : A ≠ 0) (hJ : J ≠ 0)
    (he : localJac 8 12 P Q =
        C J*(x K^17+C B*x K^16+C A*(x K^6*drift t c d^2))) : Pair P Q := by
  have hm : det P Q =
      C J * (x K^17*y K^1) +
      C (J*(B+A*t^2))*(x K^16*y K^1) +
      C (-2*J*A*t*c)*(x K^15*y K^1) +
      C (J*A*(c^2-2*t*d))*(x K^14*y K^1) +
      C (2*J*A*c*d)*(x K^13*y K^1) +
      C (J*A*d^2)*(x K^12*y K^1) +
      C (-2*J*A*t)*(x K^11*y K^2) +
      C (2*J*A*c)*(x K^10*y K^2) +
      C (2*J*A*d)*(x K^9*y K^2) +
      C (J*A)*(x K^6*y K^3) := by
    rw [det,he,drift]
    simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
    ring
  refine ⟨h₁,h₂,fun i j hs => ?_,?_,?_⟩
  · rw [hm]
    unfold silent at hs
    simp (disch := omega) only [entry_add,entry_monomial,ite_eq_right,add_zero]
  · simp only [hm,entry_add,entry_monomial]; norm_num [hJ,hA]
  · simp only [hm,entry_add,entry_monomial]; norm_num [hJ]

theorem make [CharZero K] (h : ThirdInput P Q a c d J t u) :
    ∃ F G : Plane K, Pair F G := by
  obtain ⟨r,U,V,L,ht⟩ := prepare a t u c d
  let k := tail a t u c d
  have hp : Shape (moved t c k 2 (out a t u 2 P)) 2 :=
    ⟨lower h.first t c k,ht.upper h.left h.first,
      by rw [entry_moved h.first (j := 2) (by decide)]; exact h.first.first,
      by rw [entry_moved h.first (j := 12) (by decide)]; exact h.first.last⟩
  have hq : Shape (moved t c k 3 (out a t u 3 Q)) 3 :=
    ⟨lower h.second t c k,ht.upper h.right h.second,
      by rw [entry_moved h.second (j := 3) (by decide)]; exact h.second.first,
      by rw [entry_moved h.second (j := 18) (by decide)]; exact h.second.last⟩
  refine ⟨_,_,of_source hp hq t c k (a^2)⁻¹ (β a u) (by simp [h.an])
    (show -J/(2:ℕ) ≠ 0 by simp [h.jn]) ?_⟩
  have hD : pderiv 1 (drift t c k) = 1 := by simp [drift,x,y]
  rw [moved,moved,localJac_subst_y,hD,mul_one,flip_source h]
  simp only [map_mul,map_add,map_pow,subst_x,subst_y,subst_C]

end J2.Sixfold.Last

module

public import J2.Small360.Middle
public import J2.Minors.AtNode

/-! # Moving lines along the two successive integral translations -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V G W R : Plane K}
  {z J u t c w d q : K} {f g L p : K[X]} {v i j a b m n k l : ℕ}
open Minors

def line (p : K[X]) : Plane K := y K-along p

theorem line_border (p : K[X]) : border (line p) = X-C (p.eval 0) := by
  rw [line,map_sub,border_y,border_along]

theorem line_bound (p : K[X]) : Bound (axis 1) (line p) 1 :=
  (bound_y K _).sub ((along_bound _).mono (by decide))

def Depth (z : K) (p : K[X]) (j : ℕ) (G : Plane K) : Prop :=
  ∃ W, G = line p^j*W ∧ (border W).eval z ≠ 0

theorem Depth.mul (h : Depth z p i G) (h' : Depth z p j W) : Depth z p (i+j) (G*W) := by
  obtain ⟨A,hA,h₁⟩ := h
  obtain ⟨B,hB,h₂⟩ := h'
  exact ⟨A*B,by rw [hA,hB,pow_add];ring,by rw [map_mul,eval_mul]; exact mul_ne_zero h₁ h₂⟩

theorem travel_along (a b : ℕ) (z t : K) (T : Plane K) (F : K[X]) :
    test a b z t T (along F) = zoom a b (along F) := by
  induction F using Polynomial.induction_on' with
  | add p q h k => rw [map_add,map_add,h,k,map_add]
  | monomial i c => simp [← C_mul_X_pow_eq_monomial,test,zoom]

theorem travel (a b : ℕ) (z t : K) (F : K[X]) :
    test a b z t (zoom a b (along F)) (line (C z+C t*X+X^2*F)) = x K^a*y K := by
  simp only [line,map_add,map_sub,map_mul,map_pow,along_C,along_X,travel_along]
  simp only [test,subst_C,subst_y,subst_x,← pow_mul,mul_comm b 2]
  ring

theorem extend (ha : 0 < a) (z t : K) (F L : K[X]) :
    ∃ p : K[X], p.eval 0 = z ∧ test a 1 z t (zoom a 1 (along F)) (line p) = x K^a*line L := by
  refine ⟨C z+C t*X+X^2*F+X^a*L,by simp [ha.ne'],?_⟩
  rw [line,map_add,← sub_sub,← line,map_sub,travel,map_mul,map_pow,along_X]
  simp only [test,map_mul,map_pow,subst_x,pow_one,subst_along,line]
  ring

theorem line_end (ha : 0 < a) (hb : b = 1 ∨ b = 2) (ht : b = 2 → w = 0)
    (z t : K) (F : K[X]) :
    ∃ p : K[X], p.eval 0 = z ∧ test a b z t (zoom a b (along F)) (line p) =
      x K^a*(y K-MvPolynomial.C w) := by
  rcases hb with rfl|rfl
  · simpa only [line,along_C] using extend ha z t F (C w)
  exact ⟨C z+C t*X+X^2*F,by simp,by rw [ht rfl,map_zero,sub_zero,travel]⟩

theorem Depth.travel {T : Plane K} (h : Depth z p j G)
    (ha : 0 < a) (hb : 0 < b) (he : test a b z t T (line p) = x K^a*W) :
    ∃ U, test a b z t T G = x K^(a*j)*(W^j*U) ∧ ∃ c : K, c ≠ 0 ∧ border U = C c := by
  obtain ⟨V,hV,hv⟩ := h
  refine ⟨test a b z t T V,?_,_,hv,test_border ha hb _ _ _ _⟩
  rw [hV,map_mul,map_pow,he,mul_pow,pow_mul,mul_assoc]

end J2.Small360

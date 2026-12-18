module

public import J2.Triple364.Moments
public import J2.TwoRoots.Bracket

/-! # The first odd row of the local Jacobian -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}
variable {g F G U₀ V₀ : K[X]} {a₀ b₀ c₀ d₀ v₀ : K}

def EvenTo (m : ℕ) (A : ℕ → K[X]) : Prop := ∀ i < m, i%2 = 1 → A i = 0
def Quiet (m : ℕ) (f : K[X]) : Prop := ∀ i < m, i%2 = 1 → f.coeff i = 0

theorem ends {R : Type*} [CommRing R] {u v : ℕ → R} (hm : m%2 = 1)
    (hu : ∀ i < m, i%2 = 1 → u i = 0) (hv : ∀ i < m, i%2 = 1 → v i = 0) :
    (∑ i ∈ Finset.range (m+1), u i * v (m-i)) = u 0*v m + u m*v 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ',Nat.sub_self,Nat.sub_zero]
    have h : ∀ i ∈ Finset.range m, u (i+1)*v (m+1-(i+1)) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases h : (i+1)%2 = 1
      · rw [hu _ (by omega) h,zero_mul]
      rw [hv _ (by omega) (by omega),mul_zero]
    rw [Finset.sum_eq_zero h,zero_add]

theorem Quiet.mul (h : Quiet m f) (h' : Quiet m g) : Quiet m (f*g) := by
  intro j hj ho
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => f.coeff i*g.coeff k)]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hu : i%2 = 1
  · rw [h i (by omega) hu,zero_mul]
  rw [h' _ (by omega) (by omega),mul_zero]

theorem Quiet.edge (h : Quiet m f) (h' : Quiet m g) (ho : m%2 = 1) :
    (f*g).coeff m = f.coeff 0*g.coeff m + f.coeff m*g.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => f.coeff i*g.coeff k)]
  exact ends ho h h'

theorem EvenTo.slice (h : EvenTo m (coeffX P)) (i : ℕ) : Quiet m (J2.slice P i) := by
  intro j hj ho
  rw [slice_coeff,← coeffX_coeff,h _ hj ho,coeff_zero]

theorem first (hp : EvenTo m (coeffX P)) (hq : EvenTo m (coeffX Q)) (hm : m%2 = 1) :
    coeffX (localJac 10 14 P Q) m =
      (10-(m:K[X]))*coeffX P m*derivative (border Q)-14*derivative (coeffX P m)*border Q+
      10*border P*derivative (coeffX Q m)-(14-(m:K[X]))*derivative (border P)*coeffX Q m := by
  have hd {U : Plane K} (h : EvenTo m (coeffX U)) :
      EvenTo m (coeffX (MvPolynomial.pderiv 1 U)) := by
    intro i hi ho
    rw [coeffX_dy,h i hi ho,map_zero]
  have hr {U : Plane K} (h : EvenTo m (coeffX U)) (k : ℤ) :
      EvenTo m (coeffX (radial k U)) := by
    intro i hi ho
    rw [coeffX_radial,h i hi ho,mul_zero]
  rw [localJac,coeffX_sub,coeffX_mul,coeffX_mul,ends hm (hr hp 10) (hd hq),
    ends hm (hd hp) (hr hq 14)]
  simp only [coeffX_dy,coeffX_radial]
  simp only [coeffX_zero]
  push_cast
  ring

end J2.Triple364

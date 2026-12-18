module

public import J2.Triple364.Frame
public import J2.GD.Positive.Theta

/-! # The Euler bracket as a convolution of ordinary coefficients -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}
variable {g F G U₀ V₀ : K[X]} {a₀ b₀ c₀ d₀ v₀ : K}

def cross (r s : ℤ) (f g : K[X]) := X*((r:K[X])*f*derivative g-(s:K[X])*derivative f*g)

theorem cross_coeff (r s : ℤ) (f g : K[X]) (n : ℕ) :
    (cross r s f g).coeff n =
     ∑ i ∈ Finset.range (n+1), ((r:K)*↑(n-i:ℕ)-(s:K)*↑i)*f.coeff i*g.coeff (n-i) := by
  have he : cross r s f g = C (r:K)*(f*GD.radial g) - C (s:K)*(GD.radial f*g) := by
    simp only [cross,GD.radial,map_intCast]
    ring
  rw [he,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => f.coeff i*(GD.radial g).coeff j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (GD.radial f).coeff i*g.coeff j),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [GD.radial_coeff,GD.radial_coeff]
  ring

def w (r s : ℤ) (n i : ℕ) : ℤ := r*↑(n-i:ℕ)-s*i

theorem cross_sum (r s : ℤ) (n : ℕ)
    (hf : ∀ i, e ≤ i → f.coeff i = 0) (g : K[X]) :
    (cross r s f g).coeff n =
      ∑ i ∈ Finset.range e, if i ≤ n then (w r s n i:K)*f.coeff i*g.coeff (n-i) else 0 := by
  rw [cross_coeff]
  let h := fun i => if i ≤ n then (w r s n i:K)*f.coeff i*g.coeff (n-i) else 0
  have hs : ∀ l, (l = n+1 ∨ l = e) → (∑ i ∈ Finset.range l, h i) =
      ∑ i ∈ Finset.range (n+1+e), h i := by
    intro l hl
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i _ hi
    rw [Finset.mem_range] at hi
    unfold h
    split
    · rw [hf _ (by omega),mul_zero,zero_mul]
    rfl
  rw [hs e (Or.inr rfl),← hs (n+1) (Or.inl rfl)]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [h,w,show i ≤ n by simpa using hi]

end J2.Triple364

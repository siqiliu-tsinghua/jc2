module

public import J2.Triple364.Model
public import J2.Quintic.Shift

/-! # Bounds on the quadratic and cubic coefficients of the centered quintic -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open MvPolynomial Residue IntegralAxis TwoRoots
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}

def second (P : Plane K) :=
  5*coeffX P 5*coeffX P 3-2*coeffX P 4^2

def third (P : Plane K) :=
  25*coeffX P 5^2*coeffX P 2-15*coeffX P 5*coeffX P 4*coeffX P 3+4*coeffX P 4^3

local notation "Δ" => pderiv 0

set_option maxHeartbeats 2400000 in
theorem invariants (h : Bound (axis 0) P 5) :
    let A := Δ (Δ (Δ (Δ (Δ P))))
    let B := Δ (Δ (Δ (Δ P)))
    let C := Δ (Δ (Δ P))
    2*(A*C)-B^2 = 288*vertical (second P) ∧
    3*(A^2*Δ (Δ P))-3*(A*B*C)+B^3 = 3456*vertical (third P) := by
  have he := Bound.expand_x (n := 5) h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one] at he
  simp only [second,third,map_sub,map_mul,map_pow,map_add,map_ofNat]
  generalize coeffX P 5 = A, coeffX P 4 = B, coeffX P 3 = C, coeffX P 2 = D,
    coeffX P 1 = E, coeffX P 0 = F at he ⊢
  rw [he]
  have d₀ (n : ℕ) : Δ (n:Plane K) = 0 := by
    rw [← map_natCast (MvPolynomial.C : K →+* Plane K),pderiv_C]
  have d₂ : Δ (2:Plane K) = 0 := d₀ 2
  have d₃ : Δ (3:Plane K) = 0 := d₀ 3
  have d₄ : Δ (4:Plane K) = 0 := d₀ 4
  have d₅ : Δ (5:Plane K) = 0 := d₀ 5
  have d₆ : Δ (6:Plane K) = 0 := d₀ 6
  have d₂₄ : Δ (24:Plane K) = 0 := d₀ 24
  norm_num [pderiv_mul,vertical_dx,x,d₂,d₃,d₄,d₅,d₆,d₂₄]
  constructor <;> ring

theorem Folded.width [CharZero K] (h : Folded P 5) :
    (second P).natDegree ≤ 24 ∧ (third P).natDegree ≤ 36 := by
  have hb : Bound (axis 0) P 5 := by
    intro d hd
    have ht := h.tilt d hd
    have hh := h.high d hd
    rw [wt_dir] at ht
    rw [wt_axis] at hh ⊢
    omega
  obtain ⟨R,W,hw,h₀⟩ := h.regular
  have h₁ := h₀.deriv (by decide) hw
  have h₂ := h₁.deriv (by decide) hw
  have h₃ := h₂.deriv (by decide) hw
  have h₄ := h₃.deriv (by decide) hw
  have h₅ := h₄.deriv (by decide) hw
  obtain ⟨hs,ht⟩ := invariants hb
  have hi := ((h₅.mul h₃).scale 2).sub (h₄.pow 2)
  have hj := ((((h₅.pow 2).mul h₂).scale 3).sub (((h₅.mul h₄).mul h₃).scale 3)).add (h₄.pow 3)
  norm_num at hi hj
  rw [hs] at hi
  rw [ht] at hj
  have he := (hi.of_scale (k := 288) (by decide)).degree (by decide)
  have hg := (hj.of_scale (k := 3456) (by decide)).degree (by decide)
  omega

end J2.Triple364

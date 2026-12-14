module

public import J2.IntegralAxis.Width
public import J2.Quintic.Shift

/-! # The two depressed-cubic coefficients from iterated derivatives -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open MvPolynomial Residue

variable {K : Type*} [Field K] {W P : Plane K} {p l k : ℕ} {R : Polynomial K}

def second (P : Plane K) := 3*coeffX P 3*coeffX P 1-coeffX P 2^2
def third (P : Plane K) :=
  27*coeffX P 3^2*coeffX P 0-9*coeffX P 3*coeffX P 2*coeffX P 1+2*coeffX P 2^3

local notation "D" => pderiv 0

theorem identities (h : Bound (axis 0) P 3) :
    (2:Plane K)*(D (D (D P))*D P)-(D (D P))^2 = 4*vertical (second P) ∧
    (3:Plane K)*((D (D (D P)))^2*P)-3*(D (D (D P))*D (D P)*D P)+(D (D P))^3 =
      4*vertical (third P) := by
  have he := Bound.expand_x (n := 3) h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one] at he
  simp only [second,third,map_sub,map_mul,map_pow,map_add,map_ofNat]
  generalize coeffX P 3 = A, coeffX P 2 = B, coeffX P 1 = C, coeffX P 0 = H at he ⊢
  rw [he]
  have d₂ : D (2:Plane K) = 0 := by rw [← map_ofNat (MvPolynomial.C : K →+* Plane K),pderiv_C]
  have d₃ : D (3:Plane K) = 0 := by rw [← map_ofNat (MvPolynomial.C : K →+* Plane K),pderiv_C]
  norm_num [pderiv_mul,vertical_dx,x,d₂,d₃]
  constructor <;> ring

structure Centered (P : Plane K) (k : ℕ) : Prop where
  second : (IntegralAxis.second P).natDegree ≤ 4*k
  third : (IntegralAxis.third P).natDegree ≤ 6*k

theorem Width.centered [CharZero K] (h : Width p W R P 0)
    (hp : 0 < p) (hw : pderiv 1 W = x K^l) (hk : l = p*k)
    (hb : Bound (axis 0) P 3) : Centered P k := by
  have h₁ := h.deriv hp hw
  rw [zero_add] at h₁
  have h₂ := h₁.deriv hp hw
  have h₃ := h₂.deriv hp hw
  obtain ⟨hs,ht⟩ := identities hb
  have hi := ((h₃.mul h₁).scale 2).sub (by
    rw [show l+l+l+l = (l+l)*2 by omega]
    exact h₂.pow 2 : Width p W R (D (D P)^2) (l+l+l+l))
  have hj := (((h₃.pow 2).mul h).scale 3).sub (by
    rw [show (l+l+l)*2+0 = l+l+l+(l+l)+l by omega]
    exact ((h₃.mul h₂).mul h₁).scale 3 :
      Width p W R ((3:Plane K)*(D (D (D P))*D (D P)*D P)) ((l+l+l)*2+0))
  have hm := hj.add (by
    rw [show (l+l+l)*2+0 = (l+l)*3 by omega]
    exact h₂.pow 3 : Width p W R (D (D P)^3) ((l+l+l)*2+0))
  norm_num at hi hm
  rw [hs] at hi
  rw [ht] at hm
  constructor
  · have he := (hi.of_scale (k := 4) (by decide)).degree hp
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_left_comm p 4,← hk]
    omega
  · have he := (hm.of_scale (k := 4) (by decide)).degree hp
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_left_comm p 6,← hk]
    omega

end J2.IntegralAxis

module

public import J2.LongSeventeen.Equality

/-! # A quadratic test on the two exterior branches -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial Residue Seventeen

variable {K : Type*} [Field K] {P Q R G T : Plane K} {H : K[X]}
    {v w a b c d J z : K} {i j k l m n : ℕ} {M : ℕ → ℕ → K}

namespace Centers
variable (h : Centers P Q d a b)
include h

theorem only (hk : 0 < k) (he : (border P).rootMultiplicity z = k) :
    (z = 0 ∧ k = 36) ∨ (z = d ∧ k = 12) := by
  have h₁ := two_roots h.monic.border_monic h.dn
    (show _ = 36+12 from h.monic.border_degree) h.zero h.small
  have ht := (rootMultiplicity_pos h.monic.border_ne).mp (he.symm ▸ hk)
  simp [IsRoot,h₁,sub_eq_zero] at ht
  rcases ht with rfl|rfl
  · exact .inl ⟨rfl,he.symm.trans h.zero⟩
  exact .inr ⟨rfl,he.symm.trans h.small⟩

set_option maxHeartbeats 600000 in
theorem vanish [CharZero K] [IsAlgClosed K] (r : Read P (G*Q) i v)
    (hi : i ≤ 26)
    (h₀ : x K^j ∣ zoom 1 1 (center 0 G)) (hj : i < 19+j)
    (h₁ : x K^k ∣ zoom 3 1 (move d a b G)) (hk : i < 21+k) : v = 0 := by
  by_contra hn
  obtain ⟨z,l,u,hl,he,hv,hu⟩ := r.pole (by omega) hn
  rw [map_mul] at hv
  rcases h.only hl he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have := hv.terminal_weight hu (by decide) (h.source.centered 0) (by decide)
      (by omega) (by decide : 0 < 1) rfl h.large h₀
    omega
  have hv' := (hv.shift (by decide) (by decide : 0 < 1) a).shift
    (by decide) (by decide : 0 < 2) b
  rw [map_mul,map_mul] at hv'
  have := hv'.terminal_weight hu (by decide) (((h.source.centered z).shear 1 a).shear 2 b)
    (by decide) (by omega) (by decide : 0 < 3) rfl h.depth h₁
  omega

end Centers

/-- On the small block, Y = d + a X + b X² through the second order.
The factor Y in the first summand also keeps one order at the origin. -/
def test (d a b : K) : Plane K :=
  y K^2-MvPolynomial.C d*y K-MvPolynomial.C a*(x K*y K)-MvPolynomial.C (d*b)*x K^2

theorem test_zero (d a b : K) : x K ∣ zoom 1 1 (center 0 (test d a b)) := by
  refine ⟨x K*y K^2-MvPolynomial.C d*y K-MvPolynomial.C a*x K*y K-MvPolynomial.C (d*b)*x K,?_⟩
  simp [test,zoom,center]
  ring

theorem test_three (d a b : K) : x K^3 ∣ zoom 3 1 (move d a b (test d a b)) := by
  refine ⟨(y K*x K+MvPolynomial.C b)*
    (x K^2*y K+x K*MvPolynomial.C b+MvPolynomial.C a)+MvPolynomial.C d*y K,?_⟩
  simp [test,zoom,move,center,shiftY]
  ring

def diff (d a b : K) (f g : ℕ → K) (j : ℕ) :=
  f (j+2)-d*g (j+1)-a*f (j+1)-(d*b)*f j

variable {f g : ℕ → K}

theorem Row.diff (r : Row P Q G i f) (s : Row P Q G (i+1) g) (d a b : K) :
    Row P Q (test d a b*G) (i+2) (LongSeventeen.diff d a b f g) := by
  intro j
  have h := r (j+2)
  have h₁ := (s (j+1)).scale (-d)
  have h₂ := (r (j+1)).pad (-a) 1
  have h₃ := (r j).pad (-(d*b)) 2
  rw [show i+(j+2) = i+2+j by omega] at h
  rw [show i+1+(j+1) = i+2+j by omega] at h₁
  rw [show i+(j+1)+1 = i+2+j by omega] at h₂
  rw [show i+j+2 = i+2+j by omega] at h₃
  convert ((h.add h₁).add h₂).add h₃ using 1
  · simp only [test,map_neg]
    ring
  unfold LongSeventeen.diff
  ring

theorem Row.vanish [CharZero K] [IsAlgClosed K] (h : Centers P Q d a b)
    (r : Row P Q G i f) (he : G = test d a b^n) (hi : i ≤ 18+n)
    (hj : i+j ≤ 26) (hk : i+j < 21+3*n) : f j = 0 := by
  subst G
  refine h.vanish (r j) hj (j := j+n) ?_ (by omega) (k := 3*n) ?_ hk
  · rw [map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,pow_add]
    apply mul_dvd_mul
    · simpa only [one_mul,map_pow] using zoom_y (u := 1) (v := 1) (dvd_refl (y K^j))
    exact pow_dvd_pow_of_dvd (test_zero ..) n
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,pow_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (test_three ..) n) _

end J2.LongSeventeen

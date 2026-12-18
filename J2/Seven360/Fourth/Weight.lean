module

public import J2.Seven360.Fourth.Turns

/-! # A quadratic numerator and its transforms at both ends -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial hiding C monomial
open Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


open MvPolynomial
omit [IsAlgClosed K] [CharZero K]

def quad (r e b c : K) :=
  y K^2-C e*(x K*y K)-C (r^2)*x K^2-C b*x K^3-C c*x K^4

def backQuad (r e b c : K) :=
  y K^2-C e*(x K*y K)-C (r^2)*x K^2-C b*x K-C c

def test (r e b c : K) (j k : ℕ) :=
  y K^j*quad r e b c^k

theorem quad_bound (r e b c : K) : Bound (dir 1 2) (quad r e b c) 4 := by
  have hx := bound_x K (dir 1 2)
  have hy := bound_y K (dir 1 2)
  refine ((((hy.pow 2).sub (((hx.mul hy).C_mul _).mono (by decide))).sub
    (((hx.pow 2).C_mul _).mono (by decide))).sub (((hx.pow 3).C_mul _).mono (by decide))).sub
    ((hx.pow 4).C_mul _)

theorem back_quad (r e b c : K) :
    reindex (dir 1 2) 4 1 (quad r e b c) = backQuad r e b c := by
  have h (j k : ℕ) : reindex (dir 1 2) 4 1 (x K^j*y K^k) =
      x K^(4-(j:ℤ)-2*k).toNat*y K^k := by
    rw [show x K^j*y K^k = monomial (idx j k) 1 by simp [monomial_pair],reindex_term]
    simp [wt_pair,show 4-((j:ℤ)+k*2) = 4-j-2*(k:ℤ) by ring]
  have h₁ := h 0 2
  have h₂ := h 1 1
  have h₃ := h 2 0
  have h₄ := h 3 0
  have h₅ := h 4 0
  norm_num at h₁ h₂ h₃ h₄ h₅
  simp only [quad,backQuad,map_sub,reindex_C_mul,h₁,h₂,h₃,h₄,h₅,mul_one]

theorem test_bound (r e b c : K) (j k : ℕ) :
    Bound (dir 1 2) (test r e b c j k) (↑(j+2*k:ℕ)*2) := by
  rw [show (↑(j+2*k:ℕ):ℤ)*2 = ↑j*dir 1 2 1+↑k*4 by rw [dir_one];push_cast;ring]
  exact ((bound_y K _).pow j).mul ((quad_bound r e b c).pow k)

theorem back_test (r e b c : K) (j k : ℕ) :
    invert 2 (j+2*k) (test r e b c j k) = y K^j*backQuad r e b c^k := by
  change reindex (dir 1 2) (↑(j+2*k:ℕ)*2) 1 (y K^j*quad r e b c^k) = _
  rw [show (↑(j+2*k:ℕ):ℤ)*2 = ↑j*dir 1 2 1+↑k*4 by rw [dir_one];push_cast;ring,
    ((bound_y K _).pow j).reindex_mul ((quad_bound r e b c).pow k),reindex_ypow,
    (quad_bound r e b c).reindex_pow,back_quad]

theorem tangent_quad (r z u v : K) :
    x K^2 ∣ zoom 2 1 (subst (x K) (shiftY 1 u) (center z
      (backQuad r (u+v) (z*(u-v)) (z^2)))) := by
  refine ⟨x K^2*y K^2+C (u-v)*x K*y K+C (2*z)*y K-C (u*v)-C (r^2),?_⟩
  simp only [zoom,center,shiftY,backQuad,map_sub,map_add,map_mul,map_pow,subst_C,
    subst_x,subst_y,pow_one,map_ofNat]
  ring

theorem tangent_test {G : Plane K} (h : x K^2 ∣ zoom 2 1
    (subst (x K) (shiftY 1 u) (center z G))) (j k : ℕ) :
    x K^(2*k) ∣ zoom 2 1 (subst (x K) (shiftY 1 u) (center z (y K^j*G^k))) := by
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_pow,map_pow,pow_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h k) _

end Fourth

end J2.Seven360

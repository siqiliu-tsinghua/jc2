module

public import J2.Discriminant.First

/-! # A particular solution and the discriminant at weight two -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Discriminant
open GD

variable {K : Type*} [Field K] {A B T N p q W Z D H F I : Polynomial K}
  {J s u L c : K} {m k n : ℕ}

def line (s u : K) := C s*X+C u

def quad (A : Polynomial K) (s u L : K) :=
  5*C s^2*A-4*(C s^2*X+C L)*derivative A+
    2*line s u^2*derivative (derivative A)

def cub (B : Polynomial K) (s u L : K) :=
  9*C s^2*B-(6*C s^2*X+2*C s*C u+4*C L)*derivative B+
    2*line s u^2*derivative (derivative B)

set_option maxHeartbeats 800000 in
theorem Angle.particular (h : Angle A B J)
    (hd : D = line s u*derivative A-C s*A)
    (hh : 2*H = 2*line s u*derivative B-3*C s*B+C c*A) (L : K) :
    4*D*derivative H-8*derivative D*H+2*A*derivative (cub B s u L+2*C c*D)-
      derivative A*(cub B s u L+2*C c*D)-3*derivative (quad A s u L)*B =
        -(4*C J*C L) := by
  have hd' := congrArg derivative hh
  have h₁ := congrArg derivative h.eqn
  have h₂ := congrArg derivative h₁
  rw [hd]
  simp only [quad,cub,line,map_add,map_sub,derivative_mul,derivative_ofNat,
    derivative_C,derivative_X,derivative_pow,map_natCast,mul_one,zero_mul,mul_zero,
    zero_add,add_zero] at h₁ h₂ hh hd' ⊢
  linear_combination 2*(C s*X+C u)^2*h₂ -4*(C s^2*X+C L)*h₁+4*C s^2*h.eqn+
    2*((C s*X+C u)*derivative A-C s*A)*hd'-
    4*(C s*X+C u)*derivative (derivative A)*hh

theorem quad_le [CharZero K] (A : Polynomial K) (s u L : K) :
    (quad A s u L).natDegree ≤ A.natDegree := by
  have hl : (line s u).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans (by simp)) (by simp))
  have hm : (C (s^2)*X+C L).natDegree ≤ 1 := by
    exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans (by simp)) (by simp))
  rw [quad,← map_pow,← map_ofNat C (n := 5),← map_ofNat C (n := 4),← map_ofNat C (n := 2),
    mul_assoc,mul_assoc (C 4),mul_assoc (C 2)]
  apply (natDegree_add_le ..).trans
  refine max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_
  · exact (natDegree_C_mul_le ..).trans (natDegree_C_mul_le ..)
  · apply (natDegree_C_mul_le ..).trans
    by_cases ha : 0 < A.natDegree
    · exact natDegree_mul_le.trans (by rw [natDegree_derivative]; omega)
    rw [derivative_eq_zero.mpr (by omega),mul_zero,natDegree_zero]
    omega
  · apply (natDegree_C_mul_le ..).trans
    by_cases ha : 1 < A.natDegree
    · exact natDegree_mul_le.trans (by rw [natDegree_pow,natDegree_derivative,natDegree_derivative]; omega)
    rw [derivative_eq_zero.mpr (show (derivative A).natDegree = 0 by rw [natDegree_derivative]; omega),
      mul_zero,natDegree_zero]
    omega

variable [CharZero K]

theorem Angle.second (h : Angle A B J) (hf : F.natDegree ≤ A.natDegree)
    (hd : D = line s u*derivative A-C s*A)
    (hh : 2*H = 2*line s u*derivative B-3*C s*B+C c*A)
    (he : D*derivative H-2*derivative D*H+2*A*derivative I-
      derivative A*I-3*derivative F*B = -C (J*L)) :
    ∃ j b v : K, 3*X*(4*F-quad A s u L) =
      (3*C j*X^2+3*C b*X)*derivative A-(4*C j*X+2*C b)*A+C v*X := by
  apply h.second_hom _ (q := 4*I-(cub B s u L+2*C c*D))
  · have hp := h.particular hd hh L
    unfold Linear
    rw [map_mul] at he
    simp only [map_sub,derivative_mul,derivative_ofNat] at hp ⊢
    push_cast
    linear_combination 4*he-hp
  · rw [← map_ofNat C (n := 4)]
    exact (natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans hf) (quad_le ..))

end J2.Discriminant

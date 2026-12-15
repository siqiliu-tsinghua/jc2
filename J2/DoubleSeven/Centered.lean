module

public import J2.DoubleSeven.Bounds

/-! # Subtracting the mean and the lower moments gives degrees one, two and three -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {p q f g : K[X]} {i j m n d k l : ℕ} {a : K}
open TwoTwentyEight
variable {F G H : K[X]} {c : K}

def spread (a c : K) := C a * (X+C c-1) * span K
def var₂ (F G : K[X]) := G-F^2
def var₃ (F G H : K[X]) := H-3*F*G+2*F^3

private theorem left_degree (h : ((X-C c)^i*p).natDegree ≤ i+j) : p.natDegree ≤ j := by
  by_cases hp : p = 0
  · simp [hp]
  rw [natDegree_mul (pow_ne_zero i (X_sub_C_ne_zero _)) hp,natDegree_pow,natDegree_X_sub_C] at h
  omega

theorem Short.mean (h : Short a c F G H) : (F-spread a c).natDegree ≤ 1 := by
  apply left_degree (c := c) (i := 1)
  rw [show (X-C c)^1*(F-spread a c) =
    line₁ a c F 1 + C a*C c*(C c-1)*span K by
    norm_num [line₁,jet,spread,span,Nat.choose]; ring]
  exact (natDegree_add_le _ _).trans (max_le h.p (by
    compute_degree
    all_goals have := span_degree (K := K); omega))

theorem Short.variance (h : Short a c F G H) : (var₂ F G).natDegree ≤ 2 := by
  apply left_degree (c := c) (i := 2)
  rw [show (X-C c)^2*var₂ F G = line₂ a c F G 2 - (line₁ a c F 1)^2 by
    norm_num [line₂,line₁,jet,var₂,Nat.choose]; ring]
  exact (natDegree_sub_le _ _).trans
    (max_le h.q (by rw [natDegree_pow]; have := h.p; omega))

theorem Short.skew (h : Short a c F G H) : (var₃ F G H).natDegree ≤ 3 := by
  apply left_degree (c := c) (i := 3)
  rw [show (X-C c)^3*var₃ F G H =
    var₃ (line₁ a c F 1) (line₂ a c F G 2) (line₃ a c F G H 3) by
    norm_num [line₃,line₂,line₁,jet,var₃,Nat.choose]; ring]
  have := h.p
  have := h.q
  have := h.r
  unfold var₃
  compute_degree
  all_goals omega

def chord (a b : K) := C a*(1-X)+C b*X

def ends (p : K[X]) := chord (p.eval 0) (p.eval 1)

private theorem small_expansion (h : p.natDegree ≤ i) :
    p = ∑ j ∈ Finset.range (i+1), C (p.coeff j)*X^j :=
  p.as_sum_range_C_mul_X_pow' (by omega)

theorem linear_ends (h : p.natDegree ≤ 1) : p = ends p := by
  rw [small_expansion h]
  simp [ends,chord,Finset.sum_range_succ]
  ring

theorem quadratic_ends (h : p.natDegree ≤ 2) : p = ends p + C (p.coeff 2)*span K := by
  have hh : p = C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2 := by
    simpa [Finset.sum_range_succ] using small_expansion h
  unfold ends
  conv_lhs => rw [hh]
  conv_rhs => arg 1; rw [hh]
  simp [chord,span]
  ring

theorem cubic_ends (h : p.natDegree ≤ 3) :
    p = ends p + (C (p.coeff 2+p.coeff 3)+C (p.coeff 3)*X)*span K := by
  have hh : p = C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2+C (p.coeff 3)*X^3 := by
    simpa [Finset.sum_range_succ] using small_expansion h
  unfold ends
  conv_lhs => rw [hh]
  conv_rhs => arg 1; rw [hh]
  simp [chord,span]
  ring

theorem Short.first (h : Short a c F G H) :
    F = ends F + spread a c := by
  have he := linear_ends h.mean
  rw [show ends (F-spread a c) = ends F by simp [ends,spread,span]] at he
  exact sub_eq_iff_eq_add.mp he

end J2.DoubleSeven

module

public import J2.TwoForty.Eleven.Input

/-! # The flow preserving the density of the elevenfold angle -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven
open Polynomial

variable {K : Type*} [Field K] {P Q A B : Plane K} {t b κ : K}
    {f g p q S T U V H W R : Polynomial K} {i j m n : ℕ}


def bracket (i j : ℕ) (p q : Polynomial K) :=
  (i:Polynomial K)*p*derivative q-(j:Polynomial K)*derivative p*q

theorem shift (a b n : ℕ) (hn : a+b = n+2) (p q : Polynomial K) :
    op n (bracket (a+1) (b+1) p q) =
      bracket a (b+1) (op (a+1) p) q + bracket (a+1) b p (op (b+1) q) := by
  have he := congrArg (fun i : ℕ => (i:Polynomial K)) hn
  simp only [op,GD.radial,bracket,map_sub,derivative_mul,derivative_ofNat,derivative_X,
    derivative_natCast]
  push_cast at he ⊢
  linear_combination ((a+1)*p*derivative q-(b+1)*derivative p*q)*he

theorem homogeneous (h : Eleven.Angle f g κ) : op 3 (bracket 3 4 f g) = 0 := by
  have hh : bracket 3 4 f g = -(C κ*X) := by
    rw [bracket]; push_cast; linear_combination -h.eqn
  rw [hh,op,GD.radial,map_neg,derivative_C_mul,derivative_X]
  push_cast
  ring

theorem op_add (i : ℕ) (p q : Polynomial K) : op i (p+q) = op i p+op i q := by
  simp only [op,GD.radial,map_add]; ring

theorem op_zero (i : ℕ) : op i (0 : Polynomial K) = 0 := by simp [op,GD.radial]

def second (t : K) (a : ℕ) (p S : Polynomial K) :=
  2*S-C t^2*op (a-1) (op a p)

def third (t : K) (a : ℕ) (p S U : Polynomial K) :=
  6*U-3*C t*op (a-2) (second t a p S)-C t^3*op (a-2) (op (a-1) (op a p))

theorem bracket_sub (p q u : Polynomial K) :
    bracket i j (p-q) u = bracket i j p u-bracket i j q u := by
  rw [bracket,bracket,bracket,map_sub]; ring

theorem sub_bracket (p q u : Polynomial K) :
    bracket i j u (p-q) = bracket i j u p-bracket i j u q := by
  rw [bracket,bracket,bracket,map_sub]; ring

theorem bracket_mul {a : Polynomial K} (ha : derivative a = 0) (p q : Polynomial K) :
    bracket i j (a*p) q = a*bracket i j p q := by
  rw [bracket,bracket,derivative_mul,ha]; ring

theorem mul_bracket {a : Polynomial K} (ha : derivative a = 0) (p q : Polynomial K) :
    bracket i j p (a*q) = a*bracket i j p q := by
  rw [bracket,bracket,derivative_mul,ha]; ring

theorem op_mul {a : Polynomial K} (ha : derivative a = 0) (p : Polynomial K) :
    op i (a*p) = a*op i p := by
  rw [op,op,GD.radial,GD.radial,derivative_mul,ha]; ring

theorem op_sub (i : ℕ) (p q : Polynomial K) : op i (p-q) = op i p-op i q := by
  simp only [op,GD.radial,map_sub]; ring

theorem diff_scalar (n : ℕ) (t : K) :
    derivative ((C t)^n) = 0 := by rw [← map_pow,derivative_C]

theorem bracket₁ (h : Eleven.Angle f g κ) :
    bracket 2 4 (op 3 f) g + bracket 3 3 f (op 4 g) = 0 :=
  (shift 2 3 3 rfl f g).symm.trans (homogeneous h)

theorem bracket₂ (h : Eleven.Angle f g κ) :
    bracket 1 4 (op 2 (op 3 f)) g + 2*bracket 2 3 (op 3 f) (op 4 g) +
      bracket 3 2 f (op 3 (op 4 g)) = 0 := by
  have hh := congrArg (op 2) (bracket₁ h)
  rw [op_add,shift 1 3 2 rfl,shift 2 2 2 rfl,op_zero] at hh
  linear_combination hh

theorem bracket₃ (h : Eleven.Angle f g κ) :
    bracket 0 4 (op 1 (op 2 (op 3 f))) g +
    3*bracket 1 3 (op 2 (op 3 f)) (op 4 g) +
    3*bracket 2 2 (op 3 f) (op 3 (op 4 g)) +
    bracket 3 1 f (op 2 (op 3 (op 4 g))) = 0 := by
  have hh := congrArg (op 1) (bracket₂ h)
  rw [op_add,op_add,op_mul (derivative_ofNat _),shift 0 3 1 rfl,shift 1 2 1 rfl,shift 2 1 1 rfl,
    op_zero] at hh
  linear_combination hh

theorem homogeneous₂ (h : Eleven.Angle f g κ)
    (e : bracket 1 4 S g + bracket 2 3 (C t*op 3 f) (C t*op 4 g) + bracket 3 2 f T = 0) :
    bracket 1 4 (second t 3 f S) g + bracket 3 2 f (second t 4 g T) = 0 := by
  rw [bracket_mul derivative_C,mul_bracket derivative_C] at e
  simp only [second,bracket_sub,sub_bracket,bracket_mul (derivative_ofNat 2),
    mul_bracket (derivative_ofNat 2),bracket_mul (diff_scalar _ _),
    mul_bracket (diff_scalar _ _),Nat.reduceSub]
  linear_combination 2*e-C t^2*bracket₂ h

theorem homogeneous₃ (h : Eleven.Angle f g κ)
    (e₂ : bracket 1 4 (second t 3 f S) g + bracket 3 2 f (second t 4 g T) = 0)
    (e : bracket 0 4 U g + bracket 1 3 S (C t*op 4 g) +
      bracket 2 2 (C t*op 3 f) T + bracket 3 1 f V = 0) :
    bracket 0 4 (third t 3 f S U) g + bracket 3 1 f (third t 4 g T V) = 0 := by
  have h₂ := congrArg (op 1) e₂
  rw [op_add,shift 0 3 1 rfl,shift 2 1 1 rfl,op_zero] at h₂
  rw [bracket_mul derivative_C,mul_bracket derivative_C] at e
  have hh : derivative (3*C t) = 0 := by rw [← map_ofNat C (n := 3),← map_mul,derivative_C]
  simp only [third,bracket_sub,sub_bracket,bracket_mul (derivative_ofNat 6),
    mul_bracket (derivative_ofNat 6),bracket_mul (diff_scalar _ _),
    mul_bracket (diff_scalar _ _),bracket_mul hh,mul_bracket hh,Nat.reduceSub]
  have hc := bracket₃ h
  have hS : bracket 1 3 (second t 3 f S) (op 4 g) =
      2*bracket 1 3 S (op 4 g)-C t^2*bracket 1 3 (op 2 (op 3 f)) (op 4 g) := by
    rw [second,bracket_sub,bracket_mul (derivative_ofNat 2),bracket_mul (diff_scalar _ _)]
  have hT : bracket 2 2 (op 3 f) (second t 4 g T) =
      2*bracket 2 2 (op 3 f) T-C t^2*bracket 2 2 (op 3 f) (op 3 (op 4 g)) := by
    rw [second,sub_bracket,mul_bracket (derivative_ofNat 2),mul_bracket (diff_scalar _ _)]
  rw [hS,hT] at h₂
  linear_combination 6*e-3*C t*h₂-C t^3*hc

theorem rows (h : Input P Q A B b t κ) :
    Eleven.Variation 5 (border P) (border Q)
      (second t 3 (border P) (coeffX P 2)) (second t 4 (border Q) (coeffX Q 2)) ∧
    Eleven.Variation 4 (border P) (border Q)
      (third t 3 (border P) (coeffX P 2) (coeffX P 3))
      (third t 4 (border Q) (coeffX Q 2) (coeffX Q 3)) := by
  have hj := h.jac
  rw [show MvPolynomial.C (-κ)*y K = x K^0*vertical (C (-κ)*X) by simp] at hj
  have h₂ := congrArg (fun R => coeffX R 2) hj
  have h₃ := congrArg (fun R => coeffX R 3) hj
  simp only [coeffX_x_vertical] at h₂ h₃
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,
    Finset.sum_range_zero,coeffX_dy,coeffX_radial,h.p1,h.q1,coeffX_zero] at h₂ h₃
  norm_num at h₂ h₃
  have ha := homogeneous₂ (t := t) (S := coeffX P 2) (T := coeffX Q 2) h.main (by
    unfold bracket; simp only [derivative_C_mul]; push_cast; linear_combination h₂)
  have hb := homogeneous₃ h.main (U := coeffX P 3) (V := coeffX Q 3) ha (by
    unfold bracket; simp only [derivative_C_mul]; push_cast; linear_combination h₃)
  unfold bracket at ha hb
  unfold Eleven.Variation
  push_cast at ha hb ⊢
  constructor
  · linear_combination ha
  · linear_combination hb

end J2.TwoForty.AtEleven

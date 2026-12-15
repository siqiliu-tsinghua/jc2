module

public import J2.CubicOrbit.Reduce
public import J2.Dense.Form

/-! # The two linear recurrences used to certify the cubic equations -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

variable {K : Type*} [Field K] {A H G L F : K[X]} {a b c d z : K} {i j n : ℕ}

open J2.Dense
variable {x y z : K} {U V : ℕ → Form}

def bin (m i : ℕ) : Form := .int ((-1)^m*((-1)^(m-i)*↑(m.choose i)))

def small : ℕ → Form
  | 0 => 1
  | 1 => .var
  | 2 => .second
  | 3 => .third
  | _ => 0

def mult (U V : ℕ → Form) (i : ℕ) :=
  Form.total (fun j => U j * V (i-j)) (i+1)

def stem := mult small (bin 6)

def step (a b c : ℤ) (U V : ℕ → Form) (i : ℕ) :=
  Form.total (fun j => Form.int (a+b*j+c*↑(i-j:ℕ))*U j*V (i-j)) (i+1)

theorem eval_bin (x y z : K) (m i : ℕ) :
    Form.eval x y z (bin m i) = ((1-X)^m:K[X]).coeff i := by
  have he : (1-X : K[X])^m = C ((-1:K)^m)*(X+C (-1))^m := by
    rw [map_pow,← mul_pow,map_neg,map_one]
    congr 1
    ring
  rw [he,coeff_C_mul,coeff_X_add_C_pow,bin,Form.eval_int]
  push_cast
  rfl

theorem eval_small (h : Balance A H G L) (i : ℕ) :
    Form.eval (H.coeff 1) (H.coeff 2) (H.coeff 3) (small i) = H.coeff i := by
  have h₀ := h.h0
  have hd := h.dh
  match i with
  | 0 => rw [small,Form.eval_ofNat,Nat.cast_one,h₀]
  | 1 | 2 | 3 => rfl
  | n+4 => change Form.eval _ _ _ 0 = _
           rw [Form.eval_ofNat,Nat.cast_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

theorem eval_mult (hu : ∀ j ≤ i, Form.eval x y z (U j) = A.coeff j)
    (hv : ∀ j ≤ i, Form.eval x y z (V j) = H.coeff j) :
    Form.eval x y z (mult U V i) = (A*H).coeff i := by
  rw [mult,Form.eval_total,coeff_product]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Form.eval_mul,hu j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),hv _ (by omega)]

theorem eval_stem (h : Balance (1-X) H G L) (i : ℕ) :
    Form.eval (H.coeff 1) (H.coeff 2) (H.coeff 3) (stem i) = ((1-X)^6*H).coeff i := by
  rw [mul_comm _ H]
  exact eval_mult (fun j _ => eval_small h j) (fun j _ => eval_bin ..)

theorem eval_step (a b c : ℤ) (hf : F.coeff 0 = 1)
    (hu : ∀ j, Form.eval x y z (U j) = F.coeff j)
    (hv : ∀ j < i, Form.eval x y z (V j) = G.coeff j) :
    Form.eval x y z (step a b c U V i) =
      (∑ j ∈ Finset.range (i+1),
        ((a:K)+(b:K)*j+c*↑(i-j:ℕ))*F.coeff j*G.coeff (i-j)) +
      ((a:K)+(c:K)*i)*(Form.eval x y z (V i)-G.coeff i) := by
  rw [step,Form.eval_total,← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp only [Form.eval_mul,Form.eval_int,hu,hf,Nat.sub_zero,Nat.cast_zero,mul_zero,add_zero]
    push_cast
    ring
  intro j hj hn
  simp only [Form.eval_mul,Form.eval_int,hu,hv (i-j) (by have := Finset.mem_range.mp hj; omega)]
  push_cast; ring

end J2.CubicOrbit

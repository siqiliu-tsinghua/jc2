module

public import J2.DoubleSeven.Rows

/-! # Explicit numerator polynomials for the powers of a linear probe -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {F G H' L U' V' A D b₀ b₁ b₂ b₃ : K[X]} {α : K} {r : ℕ}
open TwoTwentyEight

def jet (a c : K) (m i : ℕ) := C (-a)^i*(X-C c)^(m-i)*(m.choose i : K[X])

omit [CharZero K] [IsAlgClosed K] in
theorem probe_line (a c : K) : probe a (X-C c) = x K*vertical (C (-a))+vertical (X-C c) := by
  simp only [probe,J2.tilt,map_sub,vertical_X,vertical_C,shiftY,subst_y,subst_C,pow_one]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem probe_power (a c : K) (m i : ℕ) :
    coeffX (probe a (X-C c)^m) i = jet a c m i := by
  rw [probe_line,add_pow,coeffX_sum]
  have h (j : ℕ) : (x K*vertical (C (-a)))^j * vertical (X-C c)^(m-j) * (m.choose j : Plane K) =
      x K^j*vertical (jet a c m j) := by
    rw [mul_pow,jet,map_mul,map_mul,map_pow,map_pow,map_natCast]
    ring
  simp only [h,coeffX_x_vertical]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (Ne.symm hj)
  · intro hi
    have hh : m < i := by simpa [Nat.succ_le_iff] using hi
    simp [jet,Nat.choose_eq_zero_of_lt hh]

omit [CharZero K] [IsAlgClosed K] in
theorem probe_coeff (a c : K) (p : K[X]) (i m n j : ℕ) :
    coeffX (y K^i*probe a (X-C c)^m*vertical p^n) j = X^i*jet a c m j*p^n := by
  rw [← vertical_X,← map_pow,← map_pow,coeffX_mul_vertical,coeffX_vertical_mul,probe_power]

def line₁ (a c : K) (F : K[X]) (m : ℕ) :=
  jet a c m 0*F + span K^2*jet a c m 1

def line₂ (a c : K) (F G : K[X]) (m : ℕ) :=
  jet a c m 0*G + span K^2*(jet a c m 1*F) + span K^4*jet a c m 2

def line₃ (a c : K) (F G H : K[X]) (m : ℕ) :=
  jet a c m 0*H + span K^2*(jet a c m 1*G) + span K^4*(jet a c m 2*F) +
    span K^6*jet a c m 3

omit [CharZero K] [IsAlgClosed K] in
private theorem shift (h : k = j+l) (p q : K[X]) :
    rho k (p*(span K^j*q)) = rho l (p*q) := by
  rw [mul_left_comm,h,rho_shift]

omit [CharZero K] [IsAlgClosed K] in
private theorem reorder (p q u v : K[X]) : p*v*(q*u) = p*q*v*u := by ring

omit [CharZero K] [IsAlgClosed K] in
private theorem reorder' (p q v : K[X]) : p*v*q = p*q*v := by ring

theorem Pair.line₁_zero (h : Pair P Q R f J a c p) (t : Clearing P Q Z)
    (w : Rows Z α F G H') (hs : i+3*n ≤ 1+m) (hb : m ≤ 1+n) :
    rho 3 (X^i*p^n*line₁ a c F m) = 0 := by
  have hv := w.read1 h.toTwin t (h.tests (by decide) hs hb)
  simp only [probe_coeff] at hv
  rw [line₁,mul_add,map_add,shift (j := 2) (l := 1) rfl,reorder,reorder' (X^i) (jet _ _ _ 1)]
  exact hv

theorem Pair.line₂_zero (h : Pair P Q R f J a c p) (t : Clearing P Q Z)
    (w : Rows Z α F G H') (hs : i+3*n ≤ 2+m) (hb : m ≤ 2+n) :
    rho 5 (X^i*p^n*line₂ a c F G m) = 0 := by
  have hv := w.read2 h.toTwin t (h.tests (by decide) hs hb)
  simp only [probe_coeff] at hv
  rw [line₂,mul_add,mul_add,map_add,map_add,shift (j := 2) (l := 3) rfl,
    shift (j := 4) (l := 1) rfl,reorder,reorder (X^i) (jet _ _ _ 1),
    reorder' (X^i) (jet _ _ _ 2)]
  exact hv

theorem Pair.line₃_zero (h : Pair P Q R f J a c p) (t : Clearing P Q Z)
    (w : Rows Z α F G H') (hs : i+3*n ≤ 3+m) (hb : m ≤ 3+n) :
    rho 7 (X^i*p^n*line₃ a c F G H' m) = 0 := by
  have hv := w.read3 h.toTwin t (h.tests (by decide) hs hb)
  simp only [probe_coeff] at hv
  rw [line₃,mul_add,mul_add,mul_add,map_add,map_add,map_add,shift (j := 2) (l := 5) rfl,
    shift (j := 4) (l := 3) rfl,shift (j := 6) (l := 1) rfl,
    reorder,reorder (X^i) (jet _ _ _ 1),reorder (X^i) (jet _ _ _ 2),
    reorder' (X^i) (jet _ _ _ 3)]
  exact hv

end J2.DoubleSeven

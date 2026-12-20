module

public import J2.ThreeEightyNine.TwoRay

/-! # The first three homogeneous components of a test -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {H L F : K[X]} {l d e : ℕ}

/-- The components in degrees d, d−2, d−4 of a polynomial of fixed parity. -/
inductive Jet (K : Type*) [Field K] : ℕ → Plane K → K[X] → K[X] → K[X] → Prop
  | top {F : K[X]} {d : ℕ} (h : F.natDegree ≤ d) : Jet K d (pack d F) F 0 0
  | step {d : ℕ} {G : Plane K} {a b c : K[X]} (h : Jet K d G a b c) :
      Jet K (d+2) G 0 a b
  | add {d : ℕ} {G V : Plane K} {a b c u v w : K[X]}
      (h : Jet K d G a b c) (k : Jet K d V u v w) :
      Jet K d (G+V) (a+u) (b+v) (c+w)

namespace Jet

variable {V : Plane K} {a₀ a₁ a₂ b₀ b₁ b₂ : K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem pack_left (hf : F.natDegree ≤ d) (h : Jet K e V b₀ b₁ b₂) :
    Jet K (d+e) (pack d F*V) (F*b₀) (F*b₁) (F*b₂) := by
  induction h with
  | @top U j hu =>
    rw [← pack_mul hf hu,mul_zero]
    exact .top (natDegree_mul_le.trans (Nat.add_le_add hf hu))
  | step _ ih =>
    rw [← Nat.add_assoc,mul_zero]
    exact ih.step
  | add _ _ ih ik =>
    simp only [mul_add]
    exact ih.add ik

omit [CharZero K] [IsAlgClosed K] in
theorem mul (h : Jet K d G a₀ a₁ a₂) (k : Jet K e V b₀ b₁ b₂) :
    Jet K (d+e) (G*V) (a₀*b₀) (a₀*b₁+a₁*b₀) (a₀*b₂+a₁*b₁+a₂*b₀) := by
  induction h with
  | top hf => simpa only [zero_mul,add_zero] using pack_left hf k
  | @step i _ _ _ _ _ ih =>
    rw [show i+2+e = i+e+2 by omega]
    simpa only [zero_mul,zero_add] using ih.step
  | add _ _ ih ik =>
    convert ih.add ik using 1 <;> ring

omit [CharZero K] [IsAlgClosed K] in
theorem sq (h : Jet K d G a₀ a₁ a₂) :
    Jet K (d+d) (G^2) (a₀^2) (2*a₀*a₁) (a₁^2+2*a₀*a₂) := by
  convert h.mul h using 1 <;> ring

omit [CharZero K] [IsAlgClosed K] in
theorem cube (h : Jet K d G a₀ a₁ a₂) :
    Jet K (d+d+d) (G^3) (a₀^3) (3*a₀^2*a₁) (3*a₀*a₁^2+3*a₀^2*a₂) := by
  convert h.sq.mul h using 1 <;> ring

omit [CharZero K] [IsAlgClosed K] in
theorem constant (z : K) : Jet K 0 (MvPolynomial.C z) (C z) 0 0 := by
  have he : pack 0 (C z) = MvPolynomial.C z := by simpa using pack_single 0 0 z
  rw [← he]
  exact .top (by simp)

omit [CharZero K] [IsAlgClosed K] in
theorem neg (h : Jet K d G a₀ a₁ a₂) : Jet K d (-G) (-a₀) (-a₁) (-a₂) := by
  simpa only [zero_mul,add_zero,map_neg,map_one,neg_mul,one_mul,zero_add,Nat.zero_add]
    using (constant (-1:K)).mul h

omit [CharZero K] [IsAlgClosed K] in
theorem sub (h : Jet K d G a₀ a₁ a₂) (k : Jet K d V b₀ b₁ b₂) :
    Jet K d (G-V) (a₀-b₀) (a₁-b₁) (a₂-b₂) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

omit [CharZero K] [IsAlgClosed K] in
theorem above (h : Jet K d G a₀ a₁ a₂) (g : Twin P Q R T f J A n)
    (hl : 727+d < l) : Tested P Q 2 G l 0 := by
  induction h with
  | top hf => exact g.above hf hl
  | step _ ih => exact ih (by omega)
  | add _ _ ih ik => simpa only [add_zero] using (ih hl).add (ik hl)

omit [CharZero K] [IsAlgClosed K] in
theorem beside (h : Jet K d G a₀ a₁ a₂) (g : Twin P Q R T f J A n)
    (hd : d ≤ l) (hl : l ≡ d [MOD 2]) : Tested P Q 2 G l 0 := by
  induction h with
  | top hf => exact g.beside hf hd hl
  | step _ ih => exact ih (by omega) (by unfold Nat.ModEq at *; omega)
  | add _ _ ih ik => simpa only [add_zero] using (ih hd hl).add (ik hd hl)

theorem probe (h : Jet K d G a₀ a₁ a₂) (g : Twin P Q R T f J A n)
    (hi : i ≤ 5) (hl : l+2*i = 727+d) :
    Tested P Q 2 G l (row T i a₀ + row T (i-1) a₁ + row T (i-2) a₂) := by
  induction h generalizing i with
  | top hf => simpa only [map_zero,add_zero] using g.on_ray hf (i:=i) (by omega) hl
  | step h ih =>
    by_cases hi₀ : i = 0
    · subst i
      simpa only [map_zero,g.early 0 (by decide),Nat.zero_sub,add_zero]
        using h.above g (l:=l) (by omega)
    have hh := ih (i:=i-1) (by omega) (by omega)
    rw [g.early (i-1-2) (by omega),add_zero,show i-1-1 = i-2 by omega] at hh
    simpa only [map_zero,zero_add] using hh
  | add _ _ ih ik =>
    convert (ih hi hl).add (ik hi hl) using 1
    simp only [map_add]
    ring

theorem base (h : Jet K d G a₀ a₁ a₂) (g : Twin P Q R T f J A n)
    (hl : l = 721+d) : Tested P Q 2 G l (row T 3 a₀) := by
  have hh := h.probe g (i:=3) (l:=l) (by decide) (by omega)
  rw [g.early (3-1) (by decide),g.early (3-2) (by decide),add_zero,add_zero] at hh
  exact hh

theorem first (h : Jet K d G a₀ a₁ a₂) (g : Twin P Q R T f J A n)
    (hl : l = 719+d) (hz : row T 3 a₁ = 0) : Tested P Q 2 G l (row T 4 a₀) := by
  have hh := h.probe g (i:=4) (l:=l) (by decide) (by omega)
  rw [g.early (4-2) (by decide),hz,add_zero,add_zero] at hh
  exact hh

end Jet

end J2.ThreeEightyNine.Eights

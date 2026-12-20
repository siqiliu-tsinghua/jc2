module

public import J2.ThreeEightyNine.FiveLift
import J2.Approx.Lift

/-! # Homogenized polynomial tests on a ray of slope five -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {H L F : K[X]} {l d e : ℕ}

def pack (d : ℕ) (F : K[X]) : Plane K := reindex (dir 1 1) d 1 (vertical F)

omit [CharZero K] [IsAlgClosed K] in
theorem pack_mul (hf : F.natDegree ≤ d) (hh : H.natDegree ≤ e) :
    pack (d+e) (F*H) = pack d F * pack e H := by
  unfold pack
  rw [map_mul,Nat.cast_add]
  exact ((Approx.vertical_bound F).mono (by exact_mod_cast hf)).reindex_mul
    ((Approx.vertical_bound H).mono (by exact_mod_cast hh)) _

omit [CharZero K] [IsAlgClosed K] in
theorem pack_pow (hf : F.natDegree ≤ d) (j : ℕ) :
    pack (j*d) (F^j) = pack d F ^ j := by
  unfold pack
  rw [map_pow,Nat.cast_mul]
  exact ((Approx.vertical_bound F).mono (by exact_mod_cast hf)).reindex_pow _ _

omit [CharZero K] [IsAlgClosed K] in
theorem pack_single (d j : ℕ) (z : K) :
    pack d (C z * X^j) = MvPolynomial.C z * (x K^(d-j) * y K^j) := by
  unfold pack
  rw [map_mul,map_pow,vertical_X,vertical_C,
    show MvPolynomial.C z*y K^j = MvPolynomial.C z*(x K^0*y K^j) by simp,reindex_xy]
  simp

omit [CharZero K] [IsAlgClosed K] in
theorem pack_sum (hf : F.natDegree ≤ d) :
    pack d F = ∑ j ∈ Finset.range (d+1),
      MvPolynomial.C (F.coeff j) * (x K^(d-j) * y K^j) := by
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow' (show F.natDegree < d+1 by omega)]
  simp only [pack,map_sum]
  exact Finset.sum_congr rfl fun j _ => pack_single _ _ _

omit [CharZero K] [IsAlgClosed K] in
theorem Tested.range (V : ℕ → Plane K) (b : ℕ → K)
    (h : ∀ j ≤ d, Tested P Q 5 (V j) l (b j)) :
    Tested P Q 5 (∑ j ∈ Finset.range (d+1), V j) l (∑ j ∈ Finset.range (d+1), b j) := by
  induction d with
  | zero => simpa using h 0 le_rfl
  | succ d ih =>
    rw [Finset.sum_range_succ _ (d+1),Finset.sum_range_succ _ (d+1)]
    exact (ih (fun j hj => h j (by omega))).add (h _ le_rfl)

namespace Five

omit [CharZero K] [IsAlgClosed K] in
theorem on_ray (g : Five P Q R T f J A) (hf : F.natDegree ≤ d)
    (hi : i ≤ 136) (hl : l+5*i = 1915+d) :
    Tested P Q 5 (pack d F) l (row T i F) := by
  have he : row T i F = ∑ j ∈ Finset.range (d+1), F.coeff j * entry (T j) i 65 := by
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow' (show F.natDegree < d+1 by omega)]
    simp only [map_sum,← smul_eq_C_mul,map_smul,smul_eq_mul,row_pow]
  rw [pack_sum hf,he]
  apply Tested.range
  intro j hj
  have hh := g.toThree.ray (i:=i) (l:=l-(d-j)) (j:=j) hi (by omega)
  simpa only [show l-(d-j)+(d-j) = l by omega] using hh.pad (F.coeff j) (d-j)

omit [CharZero K] [IsAlgClosed K] in
theorem beside (g : Five P Q R T f J A) (hf : F.natDegree ≤ d)
    (hd : d ≤ l) (hl : ¬l ≡ d [MOD 5]) :
    Tested P Q 5 (pack d F) l 0 := by
  rw [pack_sum hf]
  have hh (j : ℕ) (hj : j ≤ d) :
      Tested P Q 5 (MvPolynomial.C (F.coeff j) * (x K^(d-j)*y K^j)) l 0 := by
    have h := g.toThree.off_ray (l:=l-(d-j)) (j:=j)
      (by unfold Nat.ModEq at *; omega)
    simpa only [show l-(d-j)+(d-j) = l by omega,mul_zero] using h.pad (F.coeff j) (d-j)
  simpa only [Finset.sum_const_zero] using Tested.range _ (fun _ => (0:K)) hh

end Five

end J2.ThreeEightyNine.Eights

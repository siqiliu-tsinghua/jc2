module

public import J2.ThreeEightyNine.FiveBinary
public import J2.ThreeEightyNine.TwoOrbit

/-! # Binary tests on and above the ray of slope two -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {H L F : K[X]} {l d e : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem Tested.sum2 (V : ℕ → Plane K) (b : ℕ → K)
    (h : ∀ j ≤ d, Tested P Q 2 (V j) l (b j)) :
    Tested P Q 2 (∑ j ∈ Finset.range (d+1), V j) l (∑ j ∈ Finset.range (d+1), b j) := by
  induction d with
  | zero => simpa using h 0 le_rfl
  | succ d ih =>
    rw [Finset.sum_range_succ _ (d+1),Finset.sum_range_succ _ (d+1)]
    exact (ih (fun j hj => h j (by omega))).add (h _ le_rfl)

namespace Twin

omit [CharZero K] [IsAlgClosed K] in
theorem on_ray (g : Twin P Q R T f J A n) (hf : F.natDegree ≤ d)
    (hi : i ≤ 136) (hl : l+2*i = 727+d) :
    Tested P Q 2 (pack d F) l (row T i F) := by
  have he : row T i F = ∑ j ∈ Finset.range (d+1), F.coeff j * entry (T j) i 65 := by
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow' (show F.natDegree < d+1 by omega)]
    simp only [map_sum,← smul_eq_C_mul,map_smul,smul_eq_mul,row_pow]
  rw [pack_sum hf,he]
  apply Tested.sum2
  intro j hj
  have hh := g.toThree.ray (i:=i) (l:=l-(d-j)) (j:=j) hi (by omega)
  simpa only [show l-(d-j)+(d-j) = l by omega] using hh.pad (F.coeff j) (d-j)

omit [CharZero K] [IsAlgClosed K] in
theorem beside (g : Twin P Q R T f J A n) (hf : F.natDegree ≤ d)
    (hd : d ≤ l) (hl : l ≡ d [MOD 2]) :
    Tested P Q 2 (pack d F) l 0 := by
  rw [pack_sum hf]
  have hh (j : ℕ) (hj : j ≤ d) :
      Tested P Q 2 (MvPolynomial.C (F.coeff j) * (x K^(d-j)*y K^j)) l 0 := by
    have h := g.toThree.off_ray (l:=l-(d-j)) (j:=j)
      (by unfold Nat.ModEq at *; omega)
    simpa only [show l-(d-j)+(d-j) = l by omega,mul_zero] using h.pad (F.coeff j) (d-j)
  simpa only [Finset.sum_const_zero] using Tested.sum2 _ (fun _ => (0:K)) hh


theorem early (g : Twin P Q R T f J A n) (i : ℕ) (hi : i < 3) (H : K[X]) :
    row T i H = 0 := by
  induction H using Polynomial.induction_on' with
  | add G H hg hh => rw [map_add,hg,hh,add_zero]
  | monomial j a =>
    obtain ⟨B,hb,_⟩ := g.toThree.start j
    have he : (forward T 66 j).coeff i = 0 := X_pow_dvd_iff.mp ⟨B,hb⟩ i hi
    rw [forward,slice_coeff] at he
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,row_pow,he,smul_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem above_ray (g : Twin P Q R T f J A n) (hl : 727+j < l) :
    Tested P Q 2 (y K^j) l 0 := by
  by_cases hmod : l+7*j ≡ 7*65 [MOD 2]
  · let d := (l+7*j-7*65)/2
    have he : l+7*j = 2*d+7*65 := by unfold d; unfold Nat.ModEq at hmod; omega
    have ht : Residue.Table P Q R 66 99 4 := g.table
    have h := g.rows j
    have hw := h.tilt (b:=2) (a:=1) (by simpa using g.split.level)
      (show 7+1 = 2*4 by decide) (7*j+3000)
    rw [ht.invert_moment,map_mul,map_pow,show zoom 7 2 (y K) = x K^7*y K from subst_y _ _,
      mul_pow,← pow_mul,mul_assoc,Nat.cast_one,mul_one] at hw
    obtain ⟨W,hW,hW'⟩ := hw.unpad
    refine ⟨_,W,hW,rfl,?_⟩
    change entry W l 65 = 0
    rw [← entry_pad W l 65 (7*j),← hW',he,entry_zoom 7 (by decide : 0 < 2)]
    by_contra hn
    have hh := h.numerator.invert_level (idx d 65) (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right,mul_one] at hh
    omega
  exact g.toThree.off_ray hmod

omit [CharZero K] [IsAlgClosed K] in
theorem above (g : Twin P Q R T f J A n) (hf : F.natDegree ≤ d)
    (hl : 727+d < l) : Tested P Q 2 (pack d F) l 0 := by
  rw [pack_sum hf]
  have hh (j : ℕ) (hj : j ≤ d) :
      Tested P Q 2 (MvPolynomial.C (F.coeff j) * (x K^(d-j)*y K^j)) l 0 := by
    have h := g.above_ray (l:=l-(d-j)) (j:=j) (by omega)
    simpa only [show l-(d-j)+(d-j) = l by omega,mul_zero] using h.pad (F.coeff j) (d-j)
  simpa only [Finset.sum_const_zero] using Tested.sum2 _ (fun _ => (0:K)) hh

end Twin

end J2.ThreeEightyNine.Eights

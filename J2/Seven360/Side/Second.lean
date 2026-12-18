module

public import J2.Seven360.Side.Center

/-! # The exterior second minor starts in degree 55 -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Side

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors Hankel RationalMinors

variable {α β : K}

omit [CharZero K] [IsAlgClosed K] in
theorem difference (hA : X^25 ∣ A) (ha : A.coeff 25 ≠ 0)
    (hB : X^29 ∣ B) (hD : X^30 ∣ D) (hd : D.coeff 30 ≠ 0) :
    X^55 ∣ A*D-B*B ∧ (A*D-B*B).coeff 55 ≠ 0 := by
  have h₁ : X^55 ∣ A*D := by rw [show 55 = 25+30 from rfl,pow_add]; exact mul_dvd_mul hA hD
  have h₂ : X^58 ∣ B*B := by rw [show 58 = 29+29 from rfl,pow_add]; exact mul_dvd_mul hB hB
  refine ⟨dvd_sub h₁ ((pow_dvd_pow _ (by decide : 55 ≤ 58)).trans h₂),?_⟩
  rw [coeff_sub,X_pow_dvd_iff.mp h₂ 55 (by decide),sub_zero]
  obtain ⟨F,rfl⟩ := hA
  obtain ⟨G,rfl⟩ := hD
  rw [mul_mul_mul_comm,← pow_add]
  norm_num only [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul] at ha hd ⊢
  exact mul_ne_zero ha hd

theorem second (h : Sites 12 U V f J {z} M) (p : Passage P Q U V 12 3 35 α β)
    (t : Minors.Table P Q T 48 400 1 L') :
    X^55 ∣ (principal L' 2).det ∧ (principal L' 2).det.coeff 55 ≠ 0 := by
  let u := C z*X
  let Y := y K-MvPolynomial.C z*x K
  have h₀ : Read P Q T 48 400 (L' 0) := by simpa using t 0 (by decide)
  have h₁ : Read P (y K*Q) T 48 400 (L' 1) := by simpa using t 1 (by decide)
  have h₂ := t 2 (by decide)
  have hB : Read P (Y^1*Q) T 48 400 (L' 1+-u*L' 0) := by
    convert h₁.add (mult h₀ (-u)) using 2
    simp only [Y,u,map_neg,map_mul,along_C,along_X]; ring
  have hD : Read P (Y^2*Q) T 48 400 (L' 2+-u*(L' 1+(L' 1+-u*L' 0))) := by
    convert h₂.add (mult (h₁.add hB) (-u)) using 2
    simp only [Y,u,map_neg,map_mul,along_C,along_X]; ring
  have hA := inner_at h p (A := L' 0) (T := T) (j := 0) (by simpa using h₀) (by decide)
    (k := 4) (by decide) (by decide) (i := 25) rfl
  have hb := inner_at h p hB (by decide) (k := 5) (by decide) (by decide) (i := 29) rfl
  have hd := inner_at h p hD (by decide) (k := 5) (by decide) (by decide) (i := 30) rfl
  rw [two,show L' 0*L' 2-L' 1*L' 1 =
    L' 0*(L' 2+-u*(L' 1+(L' 1+-u*L' 0)))-(L' 1+-u*L' 0)*(L' 1+-u*L' 0) by ring]
  exact difference hA.1 (hA.2 rfl) hb.1 hd.1 (hd.2 rfl)

end Side

end J2.Seven360

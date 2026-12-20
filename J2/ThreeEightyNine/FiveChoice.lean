module

public import J2.ThreeEightyNine.FiveBinary
public import J2.ThreeEightyNine.EightMother

/-! # Choosing a monic quadratic from two consecutive moment conditions -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {H L F : K[X]} {l d e : ℕ} {M W : K[X]} {r : K}

def Balanced (T : ℕ → Plane K) (A : K) (H : K[X]) : Prop :=
  ∀ j ≤ 4, row T 4 (H*X^j) = A * row T 3 (X^j)

namespace Five

omit [CharZero K] [IsAlgClosed K] in
private theorem extract (μ : K[X] →ₗ[K] K) (hf : F.natDegree ≤ d)
    (h : ∀ i < d, μ (X^i) = 0) : μ F = F.coeff d * μ (X^d) := by
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow' (show F.natDegree < d+1 by omega)]
  simp only [map_sum,← smul_eq_C_mul,map_smul,smul_eq_mul]
  rw [Finset.sum_range_succ,Finset.sum_eq_zero (fun i hi => by
    rw [h i (Finset.mem_range.mp hi),mul_zero]),zero_add]

theorem choose (g : Five P Q R T f J A) (h : Mother f F L W r) :
    ∃ M : K[X], M.Monic ∧ M.natDegree = 2 ∧ Balanced T A (F*M) := by
  let s (j : ℕ) := row T 4 (F*X^j)
  let t (j : ℕ) := A * row T 3 (X^j)
  have zero₁ (j : ℕ) (hj : j < 7) : row T 4 (X^j) = 0 := by
    rw [row_pow]
    exact not_ne_iff.mp (fun hn => hj.not_ge (g.toThree.support (r:=1) hn))
  have zero₀ (j : ℕ) (hj : j < 2) : t j = 0 := by
    unfold t
    rw [row_pow,not_ne_iff.mp (fun hn => hj.not_ge (g.toThree.support (r:=0) hn)),mul_zero]
  have low (j : ℕ) (hj : j < 4) : s j = 0 := by
    have he : (F*X^j).natDegree < 7 := by rw [natDegree_mul_X_pow _ h.cubic.ne_zero,h.three]; omega
    unfold s
    rw [extract _ he.le zero₁,coeff_eq_zero_of_natDegree_lt he,zero_mul]
  have high : s 4 = t 2 := by
    have he : (F*X^4).natDegree = 7 := by rw [natDegree_mul_X_pow _ h.cubic.ne_zero,h.three]
    unfold s t
    rw [extract _ he.le zero₁,← he,(h.cubic.mul (monic_X_pow 4)).coeff_natDegree,one_mul,he,
      row_pow,row_pow]
    simpa using g.boundary 1
  have hu : s 4 ≠ 0 := by rw [high]; unfold t; rw [row_pow]; exact mul_ne_zero g.ne g.toThree.seed
  let b := (t 3 - s 5) / s 4
  let c := (t 4 - s 6 - b * s 5) / s 4
  have hb : b*s 4 = t 3 - s 5 := div_mul_cancel₀ _ hu
  have hc : c*s 4 = t 4 - s 6 - b*s 5 := div_mul_cancel₀ _ hu
  have hd : (C b * X + C c).natDegree < 2 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    exact max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)) (by simp)
  refine ⟨X^2+(C b*X+C c),monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast hd)),
    (natDegree_add_eq_left_of_natDegree_lt (by simpa using hd)).trans (natDegree_X_pow _),?_⟩
  intro j hj
  rw [show F*(X^2+(C b*X+C c))*X^j =
    F*X^(j+2)+C b*(F*X^(j+1))+C c*(F*X^j) by ring,
    map_add,map_add,← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change s (j+2)+b*s (j+1)+c*s j = t j
  interval_cases j <;> norm_num only <;>
    simp only [low 0 (by decide),low 1 (by decide),low 2 (by decide),low 3 (by decide),
      zero₀ 0 (by decide),zero₀ 1 (by decide),hb,hc,← high] <;> ring

end Five

end J2.ThreeEightyNine.Eights

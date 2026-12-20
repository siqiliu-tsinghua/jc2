module

public import J2.ThreeEightyNine.FiveTests
public import J2.Univariate.Transform
public import J2.ThreeEightyNine.EightCut

/-! # Changing from the translated basis to ordinary powers -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {H L F : K[X]} {l d e : ℕ} {M W : K[X]} {r : K}

namespace Five

omit [CharZero K] [IsAlgClosed K] in
theorem unshift {μ : K[X] →ₗ[K] K} (h : ∀ i < d, μ ((X-C z)^i) = 0) :
    ∀ i < d, μ (X^i) = 0 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hd : ((X-C z)^i).natDegree = i := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    have hh := extract μ hd.le (fun j hj => ih j hj (by omega))
    have hc := ((monic_X_sub_C z).pow i).coeff_natDegree
    rw [hd] at hc
    rwa [h i hi,hc,one_mul,eq_comm] at hh

theorem gap (g : Five P Q R T f J A) (r : ℕ) :
    ∀ i < 5*r+2, row T (3+r) (X^i) = 0 := by
  intro i hi
  rw [row_pow]
  exact not_ne_iff.mp fun hn => hi.not_ge (g.toThree.support hn)

theorem short (g : Five P Q R T f J A) (r : ℕ) (hd : F.natDegree < 5*r+2) :
    row T (3+r) F = 0 := by
  rw [extract _ hd.le (g.gap r),coeff_eq_zero_of_natDegree_lt hd,zero_mul]

theorem at_seven (g : Five P Q R T f J A) (h : Mother f F L W r) :
    row T 4 (F*X^4) ≠ 0 := by
  have he : (F*X^4).natDegree = 7 := by rw [natDegree_mul_X_pow _ h.cubic.ne_zero,h.three]
  rw [extract _ he.le (g.gap 1),← he,(h.cubic.mul (monic_X_pow 4)).coeff_natDegree,
    one_mul,he,row_pow,g.boundary 1]
  exact mul_ne_zero (pow_ne_zero _ g.ne) g.toThree.seed

theorem early (g : Five P Q R T f J A) (i : ℕ) (hi : i < 3) (H : K[X]) :
    row T i H = 0 := by
  induction H using Polynomial.induction_on' with
  | add G H hg hh => rw [map_add,hg,hh,add_zero]
  | monomial j a =>
    obtain ⟨B,hb,_⟩ := g.toThree.start j
    have he : (forward T 66 j).coeff i = 0 := X_pow_dvd_iff.mp ⟨B,hb⟩ i hi
    rw [forward,slice_coeff] at he
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,row_pow,he,smul_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem simple_zero (ht : Tests T A H z) :
    ∀ j < 5, (twist (row T 4) H - A • row T 3) (X^j) = 0 := by
  apply unshift (z:=z)
  intro j hj
  have he := ht 1 1 j (by decide) (by decide) (by omega) (by omega)
  simp only [difference] at he
  change row T 4 ((X-C z)^j*H) - A * row T 3 ((X-C z)^j) = 0 at he
  rw [mul_comm] at he
  exact he

omit [CharZero K] [IsAlgClosed K] in
theorem double_zero (ht : Tests T A H z) :
    ∀ j < 8, (twist (row T 5) (H^2) - (2*A) • twist (row T 4) H +
      A^2 • row T 3) (X^j) = 0 := by
  apply unshift (z:=z)
  intro j hj
  have he := ht 2 2 j (by decide) (by decide) (by omega) (by omega)
  let G := (X-C z)^j
  change row T 5 (G*H*H) - A * row T 4 (G*H) -
    A * (row T 4 (G*H) - A * row T 3 G) = 0 at he
  change row T 5 (H^2*G) - 2*A * row T 4 (H*G) + A^2 * row T 3 G = 0
  rw [show H^2*G = G*H*H by ring,mul_comm H G]
  linear_combination he

theorem center_zero (g : Five P Q R T f J A) (ht : Tests T A H z)
    (h : Mother f F L W r) (hm : H = F*M) (j : ℕ) (hj : j ≤ 1) :
    row T 4 ((X-C z)^(j+1)*H*H) = 0 := by
  have he := ht 1 2 (j+1) (by decide) (by decide) (by omega) (by omega)
  let G := (X-C z)^(j+1)
  change row T 4 (G*H*H) - A * row T 3 (G*H) -
    A * (row T 3 (G*H) - A * row T 2 G) = 0 at he
  have hz : row T 3 (G*H) = 0 := by
    rw [hm,show G*(F*M) = F*(G*M) by ring]
    simpa using g.toThree.full_denominator h (r:=0) (by decide) (G*M)
  simpa only [hz,g.early 2 (by decide),mul_zero,sub_zero] using he

end Five

end J2.ThreeEightyNine.Eights

module

public import J2.ThreeEightyFour.TwelveMean

/-! # The translated quartic forced by the six derivative tests -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

open scoped Classical
variable {s : Finset K} {R A : K[X]} {u : K → K} {d t : K}

omit [IsAlgClosed K] in
theorem Moments.six (h : Moments s R u 5) (hc : s.card = 4)
    (ha : a ≠ 0) (hr : R = C a*(X-C t)^2+C 0*(X-C t)+C (-a*d)) :
    let M := mean s u t
    M 0 ≠ 0 ∧ M 1 = 0 ∧ M 2 = d/3*M 0 ∧ M 3 = 0 ∧ M 4 = d^2/5*M 0 ∧
      M 5 = 0 ∧ M 6 = d^3/7*M 0 := by
  let M := mean s u t
  have hm (i : ℕ) (hi : i ≤ 5) :
      (i+2:K)*M (i+1) - d*i*M (i-1) = 0 := by
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    unfold M
    linear_combination h.step hr hi
  have h₁ := hm 0 (by decide)
  have h₂ := hm 1 (by decide)
  have h₃ := hm 2 (by decide)
  have h₄ := hm 3 (by decide)
  have h₅ := hm 4 (by decide)
  have h₆ := hm 5 (by decide)
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆
  have he : M 2 = d/3*M 0 := by linear_combination h₂/3
  have hf : M 3 = 0 := by rw [h₁] at h₃; linear_combination h₃/4
  have hg : M 4 = d^2/5*M 0 := by rw [he] at h₄;linear_combination h₄/5
  refine ⟨?_,h₁,he,hf,hg,?_,?_⟩
  · intro hz
    change M 0 = 0 at hz
    apply h.some hc t 0
    intro j hj
    rw [zero_add]
    change M j = _
    interval_cases j <;> simp [hz,h₁,he,hf]
  · rw [hf] at h₅
    change M 5 = _
    linear_combination h₅/6
  rw [hg] at h₆
  change M 6 = d^3/7*M 0
  linear_combination h₆/7

omit [IsAlgClosed K] [CharZero K] in
theorem shift_monic (h : A.Monic) (t : K) : (A.comp (X+C t)).Monic := by
  rw [Monic,leadingCoeff_comp (by rw [natDegree_X_add_C];decide),h.leadingCoeff,
    (monic_X_add_C t).leadingCoeff,one_pow,one_mul]

omit [IsAlgClosed K] [CharZero K] in
theorem moment_node (hc : s.card = 4) (u : K → K) (t : K) (i : ℕ) :
    let A := (nodes s).comp (X+C t)
    let M := mean s u t
    A.coeff 0*M i+A.coeff 1*M (i+1)+A.coeff 2*M (i+2)+A.coeff 3*M (i+3)+M (i+4) = 0 := by
  let A := (nodes s).comp (X+C t)
  have hd : A.natDegree = 4 := by
    rw [show A = _ from rfl,natDegree_comp,natDegree_X_add_C,nodes_degree,hc,mul_one]
  have hm : A.coeff 4 = 1 := hd ▸ (shift_monic (nodes_monic s) t).coeff_natDegree
  have he := mean_sum s u t i (show A.natDegree < 5 by omega)
  rw [Finset.sum_eq_zero (fun z hz => by simp [A,eval_comp,node_zero hz])] at he
  simpa [Finset.sum_range_succ,hm] using he.symm

def legendre (d e : K) : K[X] :=
  X^4+C e*X^3+C (-6*d/7)*X^2+C (-3*d*e/5)*X+C (3*d^2/35)

omit [IsAlgClosed K] in
theorem Moments.quartic (h : Moments s R u 5) (hc : s.card = 4) (hd : R.natDegree ≤ 2)
    (hn : R ≠ 0) : ∃ t d e : K, d ≠ 0 ∧ (nodes s).comp (X+C t) = legendre d e := by
  obtain ⟨a,t,d,ha,hd',hr⟩ := h.normalize hc hd hn
  obtain ⟨hu,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.six hc ha hr
  let A := (nodes s).comp (X+C t)
  let M := mean s u t 0
  have hA : A.natDegree = 4 := by
    rw [show A = _ from rfl,natDegree_comp,natDegree_X_add_C,nodes_degree,hc,mul_one]
  have hm : A.coeff 4 = 1 := hA ▸ (shift_monic (nodes_monic s) t).coeff_natDegree
  have H₀ := moment_node hc u t 0
  have H₁ := moment_node hc u t 1
  have H₂ := moment_node hc u t 2
  norm_num [h₁,h₂,h₃,h₄,h₅,h₆] at H₀ H₁ H₂
  have he₂ : A.coeff 2 = -6*d/7 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hd') hu)
    unfold A
    linear_combination 45/4*H₂ - 15*d/4*H₀
  have he₁ : A.coeff 1 = -3*d*A.coeff 3/5 := by
    apply mul_left_cancel₀ (mul_ne_zero hd' hu)
    unfold A
    linear_combination 3*H₁
  have he₀ : A.coeff 0 = 3*d^2/35 := by
    apply mul_left_cancel₀ hu
    unfold A at he₂ ⊢
    rw [he₂] at H₀
    linear_combination H₀
  refine ⟨t,d,A.coeff 3,hd',?_⟩
  change A = _
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow' (by omega : A.natDegree < 5)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hm,he₀,he₁,he₂,legendre,map_one]
  ring

end J2.ThreeEightyFour.Twelve

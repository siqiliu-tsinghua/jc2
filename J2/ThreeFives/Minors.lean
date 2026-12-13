module

public import Mathlib.Tactic.ComputeDegree
public import J2.ThreeFives.Weights

/-! # Two minors at the quintic angle -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives.Quintic
open Polynomial

variable {K : Type*} [Field K] {i j k : ℕ} {J a b c : K} {f g : Polynomial K}

def det3 (A B C : ℕ → K) (i j k : ℕ) :=
  A i*(B j*C k-B k*C j)+A j*(B k*C i-B i*C k)+A k*(B i*C j-B j*C i)

theorem det3_zero {A B C : ℕ → K}
    (he : ∀ i < 4, a*A i+b*B i+c*C i = 0) (ha : a ≠ 0 ∨ b ≠ 0)
    (hi : i < 4) (hj : j < 4) (hk : k < 4) : det3 A B C i j k = 0 := by
  unfold det3
  rcases ha with ha|hb
  · apply mul_left_cancel₀ ha
    rw [mul_zero]
    linear_combination (B j*C k-B k*C j)*he i hi +
      (B k*C i-B i*C k)*he j hj + (B i*C j-B j*C i)*he k hk
  · apply mul_left_cancel₀ hb
    rw [mul_zero]
    linear_combination (A k*C j-A j*C k)*he i hi +
      (A i*C k-A k*C i)*he j hj + (A j*C i-A i*C j)*he k hk

def test (f : Polynomial K) := det3 (column (weightA 2) f) (column (weightB 2) f)
  (fun i => column weightC f (i+1))

theorem minors [CharZero K] (h : Case 2 5 f g J) (hi : i < 4) (hj : j < 4) (hk : k < 4) :
    test f i j k = 0 := by
  have hp : GD.Jet 5 2 17 f g := by
    rw [GD.jet_iff (by decide) (by rw [← coeff_zero_eq_eval_zero,h.f0])
      (by rw [← coeff_zero_eq_eval_zero,h.g0]),h.equation]
    exact dvd_mul_left ..
  obtain ⟨a,b,c,v,hr,ha⟩ := h.relation (hp.lower (by decide : 13 ≤ 17))
    (by have := h.degrees; omega)
  apply det3_zero (c := c) _ ha hi hj hk
  intro n hn
  have hz := hr n hn
  rw [columnA,columnB,columnC,X_pow_dvd_iff.mp
    (dvd_mul_of_dvd_right hp.theta_eq f) (n+13) (by omega),mul_zero] at hz
  exact hz

variable [CharZero K]

theorem test012 (h : Case 2 5 f g J) :
    12*(f.coeff 1)*((f.coeff 1)^3 - 4*(f.coeff 1)*(f.coeff 2) + 8*(f.coeff 3)) = 0 := by
  have hm := minors h (by decide : 0 < 4) (by decide : 1 < 4) (by decide : 2 < 4)
  norm_num [test,det3,column,weightA,weightB,weightC,Finset.sum_range_succ,h.f0] at hm
  linear_combination hm

theorem test023 (h : Case 2 5 f g J) (hx : f.coeff 1 = 0) :
    288*(f.coeff 3)^2 = 0 := by
  have hm := minors h (by decide : 0 < 4) (by decide : 2 < 4) (by decide : 3 < 4)
  norm_num [test,det3,column,weightA,weightB,weightC,Finset.sum_range_succ,h.f0,hx] at hm
  linear_combination hm

theorem cubic (h : Case 2 5 f g J) :
    f.coeff 3 = f.coeff 1*((4*f.coeff 2-f.coeff 1^2)/8) := by
  by_cases hx : f.coeff 1 = 0
  · have hz := (mul_eq_zero.mp (test023 h hx)).resolve_left (by norm_num)
    rw [hx,zero_mul,eq_zero_of_pow_eq_zero hz]
  have he := (mul_eq_zero.mp (test012 h)).resolve_left (mul_ne_zero (by norm_num) hx)
  linear_combination he/8

def initial (x y : K) := 1+C x*X+C y*X^2

def rest (b t : K) := X^4*(C b+C t*X)

theorem shape (h : Case 2 5 f g J) :
    ∃ x y b t : K, f = initial x y ^ 2 + rest b t ∧ t ≠ 0 := by
  have hz := cubic h
  have df : f.natDegree = 5 := by have := h.degrees; omega
  refine ⟨f.coeff 1/2,(4*f.coeff 2-f.coeff 1^2)/8,
    f.coeff 4-((4*f.coeff 2-f.coeff 1^2)/8)^2,f.coeff 5,?_,?_⟩
  · ext i
    by_cases hi : i ≤ 5
    · rw [initial,rest,pow_two,coeff_add,product_coeff,coeff_X_pow_mul']
      interval_cases i <;>
        norm_num [Finset.sum_range_succ,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,
          coeff_one,coeff_C,h.f0,hz,← map_pow] <;> ring
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    apply coeff_eq_zero_of_natDegree_lt
    unfold initial rest
    compute_degree
    omega
  · rw [← df,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr fun hf => by rw [hf,natDegree_zero] at df; omega

end J2.ThreeFives.Quintic

module

public import J2.FourHundred.AxisLate

/-! # The few inverse powers needed beyond order fifteen -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial GD

variable {K : Type*} [Field K] {s : Law K} {p q w v f g r t u : K[X]}
    {m n i j k : ℕ} {a b c d e : K}

variable {D : Params K}

structure Inverse (D : Params K) (v : K[X]) : Prop where
  c0 : v.coeff 0 = 1
  c1 : v.coeff 1 = 0
  c2 : v.coeff 2 = -D.a
  c3 : v.coeff 3 = -D.b
  c4 : v.coeff 4 = D.a^2
  c5 : v.coeff 5 = 2*D.a*D.b-D.l/3
  s0 : (v^2).coeff 0 = 1
  s2 : (v^2).coeff 2 = -2*D.a

theorem mul_entry (w v : K[X]) (n : ℕ) :
    (w*v).coeff n = ∑ i ∈ Finset.range (n+1), w.coeff i*v.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => w.coeff i*v.coeff j)]

theorem Series.backwards [CharZero K] (h : Series s p q w v f) (t : Fits D p) : Inverse D v := by
  have r := Row1.checked t h.root
  have hh (i : ℕ) (hi : i < 24) := h.inverse.coeff hi
  have h₁ := hh 1 (by decide)
  have h₂ := hh 2 (by decide)
  have h₃ := hh 3 (by decide)
  have h₄ := hh 4 (by decide)
  have h₅ := hh 5 (by decide)
  have hz : v.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.base]
  norm_num [coeff_one,mul_entry,Finset.sum_range_succ,r.c0,r.c1,r.c2,r.c3,r.c4,r.c5,hz] at h₁ h₂ h₃ h₄ h₅
  have he : v.coeff 2 = -D.a := by linear_combination h₂
  have hf : v.coeff 3 = -D.b := by rw [h₁] at h₃; linear_combination h₃
  refine ⟨hz,h₁,he,hf,?_,?_,?_,?_⟩
  · rw [h₁,he] at h₄
    linear_combination h₄
  · rw [he,hf] at h₅
    linear_combination h₅
  · simp [pow_two,hz]
  · norm_num [pow_two,mul_entry,Finset.sum_range_succ,hz,h₁,he]
    ring

end J2.FourHundred.Axis

module

public import J2.Five357.Bounds

/-! # Reading the quadratic correction on the first polynomial -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue

variable {K : Type*} [Field K] {P A : Plane K} {μ η ν : K}

private theorem lower (hh : Bound (dir 3 10) A 70) (hd : Bound ordinary A 21) :
    Bound (dir 1 2) (A-C (entry A 20 1)*(x K^20*y K)) 21 := by
  intro m hm
  rw [wt_dir]
  by_contra! h
  have hn := mem_support_iff.mp hm
  rw [← idx_eta m,← entry,entry_sub,entry_scale,entry_xy_one] at hn
  split at hn
  · next h =>
    rw [← h.1,← h.2,mul_one,sub_self] at hn
    exact hn rfl
  · next h' =>
    rw [mul_zero,sub_zero,entry,idx_eta] at hn
    have h₁ := hh _ (mem_support_iff.mpr hn)
    have h₂ := hd _ (mem_support_iff.mpr hn)
    rw [wt_dir] at h₁
    rw [wt_ordinary,degree_pair] at h₂
    omega

theorem correction (hh : Bound (dir 3 10) A 70) (hd : Bound ordinary A 21)
    (he : change μ η ν A = x K^21*P) :
    entry P 2 0 = 0 ∧ entry P 1 0 = η*entry P 2 1 := by
  let c := entry A 20 1
  have hx := bound_x K (dir 1 (-1))
  have ht : Bound (dir 1 (-1)) (turn μ η ν) 2 :=
    ((((bound_C _ _).mono (by decide)).add ((hx.C_mul μ).mono (by decide))).add
      (((hx.pow 2).C_mul η).mono (by decide))).add
        (((hx.pow 3).mul (bound_y _ _)).mono (by decide))
  have h := (lower hh hd).subst hx ht
  change Bound (dir 1 (-1)) (change μ η ν (A-C c*(x K^20*y K))) 21 at h
  rw [map_sub,he,map_mul,map_mul,map_pow,turn_x,turn_y,turn_C] at h
  have hv (i j : ℕ) (hi : j < i) :
      entry P i j = c*entry (turn μ η ν) (i+1) j := by
    have hl : entry (x K^21*P-C c*(x K^20*turn μ η ν)) (i+21) j = 0 := by
      by_contra hn
      have hs := h _ (mem_support_iff.mpr hn)
      rw [wt_dir,idx_left,idx_right] at hs
      omega
    rw [entry_sub,entry_pad,entry_scale,show i+21 = i+1+20 by omega,entry_pad,
      sub_eq_zero] at hl
    exact hl
  rw [hv 2 0 (by decide),hv 1 0 (by decide),hv 2 1 (by decide)]
  have hm : turn μ η ν = C ν*x K^0 + C μ*x K^1 + C η*x K^2 + x K^3*y K := by
    simp [turn]
  simp only [hm,entry_add,entry_scale,entry_x,entry_xy_one]
  norm_num
  ring

end J2.Five357

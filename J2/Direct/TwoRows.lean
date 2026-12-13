module

public import J2.Direct.Scale

/-!
# The two rational leading ratios in degree 112

Eliminate c, d, e by the first three derivative equations. Each
residual equation is multiplied by the integer clearing its denominators.
-/

@[expose] public section
noncomputable section
namespace J2.Direct.Two

variable {K : Type*} [Field K]

structure Residual (A M N B₁ B₂ B₃ B₄ B₅ : K) : Prop where
  unit : N ≠ 0
  top : (5*B₅-1)*(5*B₅-2) = 0
  f8 : -205*A*B₅ + 53*A + 320*B₄*B₅ - 94*B₄ = 0
  f7 : -35*A^2*B₅ + 25*A^2 - 60*A*B₄ + 98*B₃*B₅ - 28*B₃ + 48*B₄^2 = 0
  f6 : 465*A^3 - 900*A^2*B₄ - 1566*A*B₃ - 1925*M*B₅ + 490*M + 2800*B₂*B₅ - 770*B₂ + 2592*B₃*B₄ = 0
  f5 : 105*A^4 - 756*A^2*B₃ - 3325*A*M*B₅ + 1670*A*M - 1380*A*B₂ - 1620*M*B₄ + 3500*B₁*B₅ - 910*B₁ + 2400*B₂*B₄ + 1134*B₃^2 = 0
  f4 : 570*A^2*M - 210*A^2*B₂ - 900*A*M*B₄ - 510*A*B₁ - 441*M*B₃ + 350*N*B₅ - 105*N + 960*B₁*B₄ + 672*B₂*B₃ = 0
  f3 : 75*A^3*M - 90*A^2*B₁ - 297*A*M*B₃ - 75*A*N - 25*M^2*B₅ + 50*M^2 - 150*M*B₂ + 120*N*B₄ + 324*B₁*B₃ + 120*B₂^2 = 0
  f2 : -7*A^2*N + 31*A*M^2 - 49*A*M*B₂ - 4*M^2*B₄ - 35*M*B₁ + 21*N*B₃ + 56*B₁*B₂ = 0
  f1 : 20*A^2*M^2 - 50*A*M*B₁ - 3*M^2*B₃ - 15*M*N + 20*N*B₂ + 30*B₁^2 = 0

variable [CharZero K] {a b c d e : ℕ → K}

local notation "A" => a 2
local notation "M" => a 0
local notation "N" => d 0
local notation "B₁" => b 1
local notation "B₂" => b 2
local notation "B₃" => b 3
local notation "B₄" => b 4
local notation "B₅" => b 5

set_option maxHeartbeats 2400000 in
set_option linter.unusedSimpArgs false in
theorem reduce (h : Rows 2 a b c d e) (ha : a 3 = 1) : Residual A M N B₁ B₂ B₃ B₄ B₅ := by
  have hh := h.top
  rw [leading,ha] at hh
  norm_num at hh
  have tc2 := h.third 2 (by decide)
  norm_num at tc2
  have hc2 : c 2 = 5*A/2 := by
    linear_combination (1/2)*tc2
  have tc3 := h.third 3 (by decide)
  norm_num [ha] at tc3
  have hc3 : c 3 = 2 := by
    linear_combination (1/4)*tc3
  have td1 := h.second 1 (by decide)
  norm_num [mix,Finset.sum_range_succ] at td1
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu] at td1
  have hd1 : d 1 = -A*M + 3*B₁ := by
    linear_combination (1/1)*td1
  have td2 := h.second 2 (by decide)
  norm_num [mix,Finset.sum_range_succ] at td2
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu] at td2
  have hd2 : d 2 = 2*B₂ := by
    linear_combination (1/3)*td2
  have td3 := h.second 3 (by decide)
  norm_num [mix,Finset.sum_range_succ] at td3
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu] at td3
  have hd3 : d 3 = A^2 + 9*B₃/5 := by
    linear_combination (1/5)*td3
  have td4 := h.second 4 (by decide)
  norm_num [mix,Finset.sum_range_succ] at td4
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu] at td4
  have hd4 : d 4 = 12*A/7 + 12*B₄/7 := by
    linear_combination (1/7)*td4
  have td5 := h.second 5 (by decide)
  norm_num [mix,Finset.sum_range_succ] at td5
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu] at td5
  have hd5 : d 5 = 5*B₅/3 + 2/3 := by
    linear_combination (1/9)*td5
  have te1 := h.first 1 (by decide)
  norm_num [mix,Finset.sum_range_succ] at te1
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5] at te1
  have he1 : e 1 = A*N := by
    linear_combination (1/2)*te1
  have te2 := h.first 2 (by decide)
  norm_num [mix,Finset.sum_range_succ] at te2
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5] at te2
  have he2 : e 2 = -A^2*M + 2*A*B₁ + 3*M*B₃/20 + 3*N/4 := by
    linear_combination (1/4)*te2
  have te3 := h.first 3 (by decide)
  norm_num [mix,Finset.sum_range_succ] at te3
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5] at te3
  have he3 : e 3 = -31*A*M/21 + 5*A*B₂/3 + 4*M*B₄/21 + 5*B₁/3 := by
    linear_combination (1/6)*te3
  have te4 := h.first 4 (by decide)
  norm_num [mix,Finset.sum_range_succ] at te4
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5] at te4
  have he4 : e 4 = -A^3/8 + 33*A*B₃/20 + 5*M*B₅/24 - 5*M/12 + 5*B₂/4 := by
    linear_combination (1/8)*te4
  have te5 := h.first 5 (by decide)
  norm_num [mix,Finset.sum_range_succ] at te5
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5] at te5
  have he5 : e 5 = -12*A^2/35 + 58*A*B₄/35 + 6*B₃/5 := by
    linear_combination (1/10)*te5
  have te6 := h.first 6 (by decide)
  norm_num [mix,Finset.sum_range_succ] at te6
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5] at te6
  have he6 : e 6 = 5*A*B₅/3 - 13*A/42 + 25*B₄/21 := by
    linear_combination (1/12)*te6
  have te7 := h.first 7 (by decide)
  norm_num [mix,Finset.sum_range_succ] at te7
  simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5] at te7
  have he7 : e 7 = 25*B₅/21 - 2/21 := by
    linear_combination (1/14)*te7
  refine ⟨h.low.1,by linear_combination (1/12)*hh,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have tf8 := h.zero 8 (by decide)
    norm_num [mix,Finset.sum_range_succ] at tf8
    simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5, he1, he2, he3, he4, he5, he6, he7] at tf8
    linear_combination 21*tf8
  · have tf7 := h.zero 7 (by decide)
    norm_num [mix,Finset.sum_range_succ] at tf7
    simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5, he1, he2, he3, he4, he5, he6, he7] at tf7
    linear_combination 7*tf7
  · have tf6 := h.zero 6 (by decide)
    norm_num [mix,Finset.sum_range_succ] at tf6
    simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5, he1, he2, he3, he4, he5, he6, he7] at tf6
    linear_combination 210*tf6
  · have tf5 := h.zero 5 (by decide)
    norm_num [mix,Finset.sum_range_succ] at tf5
    simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5, he1, he2, he3, he4, he5, he6, he7] at tf5
    linear_combination 210*tf5
  · have tf4 := h.zero 4 (by decide)
    norm_num [mix,Finset.sum_range_succ] at tf4
    simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5, he1, he2, he3, he4, he5, he6, he7] at tf4
    linear_combination 70*tf4
  · have tf3 := h.zero 3 (by decide)
    norm_num [mix,Finset.sum_range_succ] at tf3
    simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5, he1, he2, he3, he4, he5, he6, he7] at tf3
    linear_combination 30*tf3
  · have tf2 := h.zero 2 (by decide)
    norm_num [mix,Finset.sum_range_succ] at tf2
    simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5, he1, he2, he3, he4, he5, he6, he7] at tf2
    linear_combination 7*tf2
  · have tf1 := h.zero 1 (by decide)
    norm_num [mix,Finset.sum_range_succ] at tf1
    simp (disch := decide) only [h.a1, h.c1, h.c0, ha, hc2, hc3, h.au, h.bu, h.cu, h.du, h.eu, hd1, hd2, hd3, hd4, hd5, he1, he2, he3, he4, he5, he6, he7] at tf1
    linear_combination 10*tf1

end J2.Direct.Two

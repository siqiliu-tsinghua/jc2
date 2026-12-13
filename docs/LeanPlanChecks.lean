import Std

/-!
形式化方案的独立小样。用 Lean 4.35.0 运行 `lean docs/LeanPlanChecks.lean`。
这里只检查逻辑组合和三个条件引理。实际多项式对产生这些条件的证明尚待建立。
-/

namespace J2Plan

/-- 任何最小反例至少实现一个枚举项。每项须排除所有实现。 -/
theorem close {Pair : Type _} {Key : Type _} (bad : Pair → Prop)
    (realizes : Pair → Key → Prop) (keys : List Key)
    (cover : ∀ x, bad x → ∃ k ∈ keys, realizes x k)
    (exclude : ∀ k ∈ keys, ∀ x, bad x → realizes x k → False) :
    ∀ x, ¬ bad x := by
  intro x hx
  obtain ⟨k, hk, hr⟩ := cover x hx
  exact exclude k hk x hx hr

/-- 给定上升边的必要整数条件，推出 d ≥ 27。
    用加法等式书写 D = uB - vM 和 M - B = ND，避免自然数截断减法。 -/
theorem edge_bound {d g s M B u v D N : Nat}
    (hd : d = s * g) (hs : 3 ≤ s)
    (hg : M + B ≤ g) (hB : 0 < B) (hM : B < M)
    (hv : 0 < v) (hD : u ≤ D) (hN : 0 < N)
    (hline : D + v * M = u * B) (hend : B + N * D = M) :
    27 ≤ d := by
  have hj : 2 ≤ 1 + v * N := by
    have := Nat.mul_pos hv hN
    omega
  have hmul : D * (1 + v * N) + v * B = u * B := by
    calc
      _ = D + v * (B + N * D) := by grind
      _ = u * B := by rw [hend, hline]
  have hb : 1 + v * N < B := by
    have := Nat.mul_le_mul_right B hD
    have := Nat.mul_pos hv hB
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    omega
  have h : M * (1 + v * N) = B * (1 + u * N) := by
    calc
      _ = B + (D + v * M) * N := by grind
      _ = B * (1 + u * N) := by
        rw [hline]
        grind
  have h9 : 9 ≤ g := by
    by_cases h4 : 4 ≤ B
    · omega
    · have h3 : B = 3 := by omega
      have h2 : 1 + v * N = 2 := by omega
      rw [h3, h2] at h
      omega
  rw [hd]
  exact Nat.mul_le_mul hs h9

-- 小样使用 Lean 自带的代数接口。正式工程在 mathlib 的域上调用相应引理。
open Lean.Grind

/-- 研究底稿 jacobian_51_64.md §5 的末端消元。假设已提取并清分母的三行。
    结论正是常数行 μ₀ = n(b-ma) 被迫为零。 -/
theorem last_rows64 {R : Type _} [Field R] [IsCharP R 0]
    (a b e l m n : R) (he : e ≠ 0)
    (h5 : 5*a^4 - 36*a^2*e + 54*e^2 = 0)
    (h4 : l * (5*a^2 - 16*e) = 0)
    (h2 : n * (3*e - a^2) + l * (8*b - 7*m*a) = 0) :
    n * (b - m*a) = 0 := by
  have h₁ : 5*a^2 - 16*e ≠ 0 := by grind
  have h₂ : 3*e - a^2 ≠ 0 := by grind
  have h₃ : l = 0 := by grind
  have h₄ : n = 0 := by grind
  grind

/-- 正文 §3.1 式 (3) 中 G = 0 的必要性，保留任意阶 m。 -/
theorem scale_elim {R : Type _} [Field R] (m : Nat) (δ f b c j : R)
    (hc : c ≠ 0) (hf : δ^m * f = c)
    (hb : δ^(m+1) * b = -c * j) :
    j^m * f^(m+1) = (-1 : R)^m * c * b^m := by
  rw [Semiring.pow_succ] at hb
  have h : j * f = (-1 : R) * (δ * b) := by grind
  have hp := congrArg (fun x : R => x^m) h
  change (j * f)^m = ((-1 : R) * (δ * b))^m at hp
  rw [CommSemiring.mul_pow, CommSemiring.mul_pow, CommSemiring.mul_pow] at hp
  rw [Semiring.pow_succ]
  grind

#print axioms close
#print axioms edge_bound
#print axioms last_rows64
#print axioms scale_elim

end J2Plan

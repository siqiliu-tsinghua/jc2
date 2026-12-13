module

public import J2.OneFiftySix.Parity

/-! # Integral normalization of the two leading rows -/

@[expose] public section
namespace J2.OneFiftySix

def topP : ℕ → ℤ
  | 0 => 3
  | 2 => 10
  | 4 => 8
  | 6 => 4
  | _ => 0

def topQ : ℕ → ℤ
  | 1 => 63
  | 3 => 140
  | 5 => 168
  | 7 => 96
  | 9 => 32
  | _ => 0

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

structure Fixed (P Q : Plane K) : Prop extends Frame P Q where
  top₁ : ∀ j, entry P 2 j = topP j
  top₂ : ∀ j, entry Q 3 j = topQ j

theorem Frame.fixed (h : Frame P Q) (hh : Head (coeffX P 2) (coeffX Q 3)) :
    ∃ U V : Plane K, Fixed U V := by
  have par := hh.parity
  obtain ⟨a,ha,h₄,h₂,h₀,h₇,h₅,h₃,h₁⟩ := par.coefficients
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  subst a
  have hn : s ≠ 0 := fun e => ha (by rw [e]; simp)
  have h₆ : (coeffX P 2).coeff 6 = 1 := hh.da ▸ hh.ma.coeff_natDegree
  have h₉ : (coeffX Q 3).coeff 9 = 1 := hh.db ▸ hh.mb.coeff_natDegree
  refine ⟨_,_,h.scale hn (p := 4/s^6) (q := 32/s^9)
    (div_ne_zero (by norm_num) (pow_ne_zero _ hn)) (div_ne_zero (by norm_num) (pow_ne_zero _ hn)),?_,?_⟩
  · intro j
    rw [entry_dilate,one_pow,one_mul,← coeffX_coeff]
    by_cases hj : 6 < j
    · rw [par.even j (by omega) (by omega) (by omega) (by omega)]
      unfold topP
      split <;> first | omega | simp
    interval_cases j <;> norm_num [topP,h₆,h₄]
    all_goals try simp (disch := decide) only [par.even,or_true]
    all_goals field_simp; try norm_num
    · linear_combination h₀
    · linear_combination 2*h₂
  · intro j
    rw [entry_dilate,one_pow,one_mul,← coeffX_coeff]
    by_cases hj : 9 < j
    · rw [par.odd j (by omega) (by omega) (by omega) (by omega) (by omega)]
      unfold topQ
      split <;> first | omega | simp
    interval_cases j <;> norm_num [topQ,h₉,h₇]
    all_goals try simp (disch := decide) only [par.odd,or_true]
    all_goals field_simp; try norm_num
    · linear_combination h₁
    · linear_combination 4*h₃
    · linear_combination 8*h₅

end J2.OneFiftySix

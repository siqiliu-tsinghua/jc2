module

public import J2.OneFortyFour.Start

/-! # The other two vertices determine the binomial edge -/

@[expose] public section
noncomputable section
namespace J2.OneFortyFour

variable {K : Type*} [Field K] {P Q : Plane K} {a b c d e : K}

theorem Frame.edge (h : Frame P Q) (i : ℕ) :
    ∑ a ∈ Finset.range (i+1), (6*↑(i-a:ℕ)-9*(a:K))*entry P a (4+a)*entry Q (i-a) (6+(i-a)) = 0 := by
  rw [← h.source i (10+i) (by omega) (by omega),← pairs]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  rw [Finset.sum_eq_single (4+a)]
  · rw [pair,show 10+i-(4+a) = 6+(i-a) by omega]
    push_cast; ring
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hlt|hgt
    · rw [pair,h.snd.vanish (by omega : 3 < i-a ∨ 2*3+(i-a) < 10+i-b),mul_zero]
    · rw [pair,h.fst.vanish (by omega : 2 < a ∨ 2*2+a < b),mul_zero,zero_mul]
  · intro hn
    exact absurd (Finset.mem_range.mpr (by omega : 4+a < 10+i+1)) hn

structure Highest (a b c d e : K) : Prop where
  nz : b ≠ 0
  one : 6*c-9*a = 0
  two : 12*d-3*a*c-18*b = 0
  three : 18*e+3*a*d-12*b*c = 0
  four : 9*a*e-6*b*d = 0

theorem Initial.highest (h : Initial P Q) : Highest
    (entry P 1 5) (entry P 2 6) (entry Q 1 7) (entry Q 2 8) (entry Q 3 9) := by
  have h₁ := h.edge 1
  have h₂ := h.edge 2
  have h₃ := h.edge 3
  have h₄ := h.edge 4
  have hp (i j : ℕ) (hi : 2 < i) : entry P i j = 0 := h.fst.vanish (.inl hi)
  have hq (i j : ℕ) (hi : 3 < i) : entry Q i j = 0 := h.snd.vanish (.inl hi)
  norm_num [Finset.sum_range_succ,h.p₄,h.q₆] at h₁ h₂ h₃ h₄
  simp (disch := decide) only [hp,hq,zero_mul,mul_zero,zero_add] at h₃ h₄
  refine ⟨h.fst.high,?_,?_,?_,?_⟩
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃
  · linear_combination h₄

variable [CharZero K]

theorem Highest.solve (h : Highest a b c d e) : a ≠ 0 ∧
    (a = 2 → b = 1 ∧ c = 3 ∧ d = 3 ∧ e = 1) := by
  obtain ⟨hn,h₁,h₂,h₃,h₄⟩ := h
  have hc : c = 3*a/2 := by linear_combination h₁/6
  subst c
  have hd : d = 3*a^2/8+3*b/2 := by linear_combination h₂/12
  subst d
  have he : e = 3*a*b/4-a^3/16 := by linear_combination h₃/18
  subst e
  have hs : (a^2-4*b)^2 = 0 := by linear_combination -16*h₄/9
  have hb : b = a^2/4 := by linear_combination (-1/4)*eq_zero_of_pow_eq_zero hs
  subst b
  exact ⟨fun ha => hn (by rw [ha]; norm_num),by rintro rfl; norm_num⟩

structure Fixed (P Q : Plane K) : Prop extends Initial P Q where
  u₁ : entry P 1 5 = 2
  u₂ : entry P 2 6 = 1
  v₁ : entry Q 1 7 = 3
  v₂ : entry Q 2 8 = 3
  v₃ : entry Q 3 9 = 1

theorem Initial.fixed (h : Initial P Q) : ∃ U V : Plane K, Fixed U V := by
  have ht := h.highest.solve.1
  let t : K := 2/entry P 1 5
  have hn : t ≠ 0 := div_ne_zero (by norm_num) ht
  have g : Initial (dilate t 1 1 P) (dilate t 1 1 Q) := by
    refine ⟨h.scale hn one_ne_zero one_ne_zero one_ne_zero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp only [entry_dilate,pow_zero,one_pow,mul_one,one_mul,h.p₁,h.p₂,h.p₃,h.p₄,
      h.q₁,h.q₂,h.q₃,h.q₄,h.q₅,h.q₆]
  have hu : entry (dilate t 1 1 P) 1 5 = 2 := by
    simp [entry_dilate,t,ht]
  obtain ⟨h₂,h₃,h₄,h₅⟩ := g.highest.solve.2 hu
  exact ⟨_,_,g,hu,h₂,h₃,h₄,h₅⟩

end J2.OneFortyFour

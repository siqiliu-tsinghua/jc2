module

public import J2.LongSeventeen.Difference
public import J2.Poles.Angle

/-! # The ninth residue row after two centred differences -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial Residue Seventeen

variable {K : Type*} [Field K] {P Q R G T : Plane K} {H : K[X]}
    {v w a b c d J z : K} {i j k l m n : ℕ} {M : ℕ → ℕ → K}
variable {f g s : K[X]} {u : K}

theorem early (t : Values P Q M) (p : Site P Q f g s u J) (hi : i ≤ 8)
    (hj : j ≤ 12) (hl : 3*i+33 < j+51) : M i j = 0 := by
  have hw : Bound (inward 1 3) (y K^j*Q) (-((1:ℕ)*↑(j+51:ℕ):ℤ)) := by
    simpa only [Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_ofNat,neg_add] using
      (weight_y K j).mul p.q
  exact (t i hi j).early (by decide) (by decide : 0 < 1) (by decide : 0 < 3)
    p.p hw (by omega) (by omega)

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem first_vanish (t : Values P Q M) (p : Site P Q f g s u J)
    (hz : M 7 2 = 0) : M 8 5 = 0 := by
  obtain ⟨α,c,hc⟩ := p.move
  have h₁ := t.next₁ p hc (by decide : 7 ≤ 8) (j := 2) rfl
  have h₂ := t.next₁ p hc (by decide : 8 ≤ 8) (j := 5) rfl
  norm_num [hz] at h₁
  have he : α = 0 := h₁.resolve_right (t.nonzero p).2
  simpa [he] using h₂

structure Ninth (M : ℕ → ℕ → K) : Prop where
  quiet : M 7 2 = 0
  left : M 9 8 = 0
  middle : M 7 3*M 9 9 = (M 8 6)^2
  right : M 9 10 = 0

theorem narrow (h : Centers P Q d a b) (h₇ : Row P Q 1 18 (M 7))
    (h₈ : Row P Q 1 17 (M 8)) (h₉ : Row P Q 1 16 (M 9))
    (hn : M 7 3 ≠ 0)
    (low : M 7 2 = 0 → M 8 5 = 0)
    (gap₇ : ∀ j, 4 ≤ j → j ≤ 10 → M 7 j = 0)
    (gap₈ : ∀ j, 7 ≤ j → j ≤ 10 → M 8 j = 0) : Ninth M := by
  have f₇ (j : ℕ) (hj : j ≤ 2) : M 7 j = 0 :=
    h₇.vanish h (n := 0) (by simp) (by decide) (by omega) (by omega)
  have f₈ (j : ℕ) (hj : j ≤ 3) : M 8 j = 0 :=
    h₈.vanish h (n := 0) (by simp) (by decide) (by omega) (by omega)
  have f₉ (j : ℕ) (hj : j ≤ 4) : M 9 j = 0 :=
    h₉.vanish h (n := 0) (by simp) (by decide) (by omega) (by omega)
  have g₈ (j : ℕ) (hj : j ≤ 4) : diff d a b (M 8) (M 7) j = 0 :=
    (h₈.diff h₇ d a b).vanish h (n := 1) (by simp) (by decide) (by omega) (by omega)
  have g₉ (j : ℕ) (hj : j ≤ 5) : diff d a b (M 9) (M 8) j = 0 :=
    (h₉.diff h₈ d a b).vanish h (n := 1) (by simp) (by decide) (by omega) (by omega)
  have sqr (j : ℕ) (hj : j ≤ 6) :
      diff d a b (diff d a b (M 9) (M 8)) (diff d a b (M 8) (M 7)) j = 0 :=
    ((h₉.diff h₈ d a b).diff (h₈.diff h₇ d a b) d a b).vanish h (n := 2)
      (by simp [sq]) (by decide) (by omega) (by omega)
  have e₄ := g₈ 2 (by decide)
  have e₅ := g₈ 3 (by decide)
  have e₆ := g₈ 4 (by decide)
  have l := f₇ 2 le_rfl
  have hm := low l
  norm_num [diff,f₈ 2 (by decide),f₈ 3 le_rfl,hm,gap₇ 4 le_rfl (by decide),
    gap₇ 5 (by decide) (by decide)] at e₄ e₅ e₆
  have ha : a = 0 := e₅.resolve_right ((sub_eq_zero.mp e₄).trans_ne (mul_ne_zero h.dn hn))
  subst a
  have r₅ := g₉ 3 (by decide)
  have r₆ := g₉ 4 (by decide)
  have r₇ := g₉ 5 (by decide)
  norm_num [diff,f₉ 3 (by decide),f₉ 4 le_rfl,hm] at r₅ r₆ r₇
  have u₄ := sqr 4 (by decide)
  have u₅ := sqr 5 (by decide)
  have u₆ := sqr 6 (by decide)
  norm_num [diff,f₉ 4 le_rfl,hm,gap₇ 6 (by decide) (by decide),
    gap₇ 7 (by decide) (by decide),gap₇ 8 (by decide) (by decide),gap₈ 7 le_rfl (by decide),
    gap₈ 8 (by decide) (by decide),gap₈ 9 (by decide) (by decide)] at u₄ u₅ u₆
  have r₈ : M 9 8 = 0 := by simpa only [r₆,mul_zero,sub_zero] using u₄
  refine ⟨l,r₈,?_,by simpa only [r₆,r₈,mul_zero,sub_zero] using u₆⟩
  have hh : M 9 9 = (d*b)^2*M 9 5 := by linear_combination u₅ + 2*d*b*r₇
  rw [hh,sub_eq_zero.mp r₅,sub_eq_zero.mp e₆,sub_eq_zero.mp e₄]
  ring

theorem ninth
    (t : Moments 24 1 P Q M) (v : Values P Q M)
    (ht : Level (dir 1 1) Q 72) (r : Back (invert 1 48 P) (invert 1 72 Q))
    (p : Site P Q f g s u J) : Ninth M := by
  obtain ⟨hn,hn'⟩ := v.nonzero p
  obtain ⟨d,a,b,hs⟩ := r.centers (backward t ht rfl) (backward t ht rfl) hn hn'
  exact narrow hs (backward t ht rfl) (backward t ht rfl) (backward t ht rfl)
    hn' (first_vanish v p) (fun j hj hj' => early v p (by decide) (by omega : j ≤ 12) (by omega))
    (fun j hj hj' => early v p (by decide) (by omega : j ≤ 12) (by omega))

end J2.LongSeventeen

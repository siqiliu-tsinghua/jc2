module

public import J2.TwoTwentyEight.Short
public import J2.Transfer.Head

/-! # The variance and linear coefficient constraint at the conjugate pair -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial QuadraticChart Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ} {D E U V : Polynomial K} {m n : ℕ} {c t : K}

section
omit [CharZero K] [IsAlgClosed K]

theorem next_mul (ha : U.natDegree ≤ m) (hb : V.natDegree ≤ n) (hm : 0 < m) (hn : 0 < n) :
    (U*V).coeff (m+n-1) = U.coeff m*V.coeff (n-1)+U.coeff (m-1)*V.coeff n := by
  have he := mul_coeff_one (reflect m U) (reflect n V)
  rw [← reflect_mul _ _ ha hb,coeff_reflect,coeff_reflect,coeff_reflect,coeff_reflect,
    coeff_reflect,revAt_le (by omega : 1 ≤ m+n),revAt_le (by omega : 0 ≤ m),
    revAt_le hn,revAt_le hm,revAt_le (Nat.zero_le n),tsub_zero,tsub_zero] at he
  exact he

theorem top_next (ha : U.Monic) (hd : U.natDegree = m) (hm : 0 < m)
    (hb : V.natDegree ≤ n) (hn : 0 < n) :
    (U*V).coeff (m+n) = V.coeff n ∧
    (U*V).coeff (m+n-1) = V.coeff (n-1)+U.nextCoeff*V.coeff n := by
  have hc := ha.coeff_natDegree
  rw [hd] at hc
  rw [coeff_mul_add_eq_of_natDegree_le hd.le hb,next_mul hd.le hb hm hn,
    nextCoeff_of_natDegree_pos (by omega : 0 < U.natDegree),hd,hc,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

theorem span_next : (span K).nextCoeff = -1 := by
  rw [nextCoeff_of_natDegree_pos (show 0 < (span K).natDegree by rw [span_degree]; decide),
    span_degree,span]
  simp

theorem Mother.next (h : Mother f M) : (f^2).coeff 31 = 2*M.coeff 1-14 := by
  have hd : (f^2).natDegree = 32 := by
    rw [h.factor,natDegree_pow,natDegree_mul (pow_ne_zero _ span_monic.ne_zero) h.monic.ne_zero,
      natDegree_pow,span_degree,h.degree]
  have he := nextCoeff_of_natDegree_pos (show 0 < (f^2).natDegree by omega)
  rw [hd,h.factor,((span_monic.pow _).mul h.monic).nextCoeff_pow,
    (span_monic.pow _).nextCoeff_mul h.monic,span_monic.nextCoeff_pow,span_next,
    nextCoeff_of_natDegree_pos (show 0 < M.natDegree by rw [h.degree]; decide),h.degree] at he
  norm_num [nsmul_eq_mul] at he
  rw [← h.factor] at he
  linear_combination -he

theorem Rows.sixteen (r : Rows P M D E) (hm : Mother f M) (hf : border P = f^2)
    (hp : Bound (dir 2 1) P 32) (hh : Bound (dir 2 1) (P-principal c t) 30) :
    D.natDegree ≤ 4 ∧ 16*D.coeff 3+(18-14*M.coeff 1)*D.coeff 4 = 0 ∧
    (32*E-15*D^2).natDegree ≤ 6 := by
  have hd := r.first_bound hm (k := 4) (quadratic_degree hp rfl)
  have he := r.second_bound (k := 8) (quadratic_degree hp rfl)
  have h₁ := top_next ((span_monic.pow 12).mul hm.monic) (m := 26)
    (by rw [natDegree_mul (pow_ne_zero _ span_monic.ne_zero) hm.monic.ne_zero,natDegree_pow,
      span_degree,hm.degree]) (by decide) hd (by decide)
  have h₂ := top_next ((span_monic (K := K)).pow 10) (m := 20)
    (by rw [natDegree_pow,span_degree]) (by decide) he (by decide)
  rw [(span_monic.pow _).nextCoeff_mul hm.monic,span_monic.nextCoeff_pow,span_next,
    nextCoeff_of_natDegree_pos (show 0 < M.natDegree by rw [hm.degree]; decide),hm.degree] at h₁
  rw [span_monic.nextCoeff_pow,span_next] at h₂
  norm_num [nsmul_eq_mul] at h₁ h₂
  obtain ⟨ht,h₃,h₄,h₅,h₆⟩ := head_coeff hh
  rw [hf,hm.next] at ht
  rw [r.first,h₁.1] at h₃
  rw [r.first,h₁.2,h₃,← ht] at h₄
  rw [r.second,h₂.1] at h₅
  rw [r.second,h₂.2,← ht] at h₆
  have hD : D.coeff 3 = (18-14*M.coeff 1)*c := by linear_combination h₄
  refine ⟨hd,by rw [h₃,hD]; ring,?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul]
  rcases lt_trichotomy j 8 with hl|rfl|hl
  · rw [show j = 4+4-1 by omega,sq,next_mul hd hd (by decide) (by decide)]
    norm_num only [hD,h₃]
    linear_combination 16*h₆+160*h₅
  · rw [sq,coeff_mul_add_eq_of_natDegree_le hd hd,h₃]
    linear_combination 16*h₅
  rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt hl),
    coeff_eq_zero_of_natDegree_lt (show (D^2).natDegree < j by rw [natDegree_pow]; omega)]
  ring

end

/-- Each branch keeps the variance for its actual number of roots. -/
inductive Regime (M D E N : Polynomial K) : Prop
  | full (hn : N.natDegree ≤ 2) (hv : (16*E-7*D^2).natDegree ≤ 4)
  | line (hn : N.natDegree ≤ 1) (hd : D.coeff 6 = 0 ∨
      D.coeff 5+(2-M.coeff 1)*D.coeff 6 = 0) (hv : (16*E-7*D^2).natDegree ≤ 6)
  | short (hn : N.natDegree ≤ 1) (hd : D.natDegree ≤ 4) (hv : (16*E-7*D^2).natDegree ≤ 7)
  | pair (hd : D.natDegree ≤ 4) (hl : 16*D.coeff 3+(18-14*M.coeff 1)*D.coeff 4 = 0)
      (hv : (32*E-15*D^2).natDegree ≤ 6)

def HasRegime (P Q : Plane K) (f : Polynomial K) : Prop :=
  ∀ {M D E N : Polynomial K} {Z : Plane K}, Mother f M → Rows P M D E →
    Cleared P Q Z → coeffX Z 5 = span K^4*N → D.natDegree ≤ 6 → Regime M D E N

theorem Rows.regime (r : Rows P M D E) (hm : Mother f M) (h : Twin P Q R f J)
    (hc : Bound (axis 0) P 8 ∨ QuadraticPair P 32 8)
    (t : Cleared P Q Z) {N : Polynomial K} (hn : coeffX Z 5 = span K^4*N) :
    Regime M D E N := by
  rcases hc with hp|⟨hp,z,hz,_,hw⟩
  · obtain ⟨p,q⟩ := h.boxes hp
    rcases t.degree h.core p q hn with hl|⟨he,G,hG⟩
    · rcases h.alternative hp with he|⟨G,hG⟩
      · exact .short hl (r.first_bound hm (quadratic_degree he rfl)) (r.short_bound hm h hp he)
      have hd := r.first_bound hm (k := 5) (small_row h.table.monic (by decide))
      exact .line hl (.inl (coeff_eq_zero_of_natDegree_lt (by omega))) (r.variance hm h.first p (a := 3) hG)
    exact .full he.le (r.variance hm h.first p (a := 4) hG)
  have hl : Bound (dir 2 1) P 32 := hp
  obtain ⟨A,he,hu⟩ := express_lift (m := 16) hz hl hw
  obtain ⟨t,ht⟩ := leading_pair he hu h.table.monic.border_top
  obtain ⟨ha,hb,hv⟩ := r.sixteen hm h.first hl ht
  exact .pair ha hb hv

end J2.TwoTwentyEight

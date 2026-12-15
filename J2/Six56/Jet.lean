module

public import J2.Six56.Eliminate
public import J2.GD.Terminal

/-! # The third weighted residue of a terminal 5 to 6 sextuple is nonzero -/

@[expose] public section
noncomputable section
namespace J2.Six56
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {a b c d h x y z : K}
    {A B R f g : K[X]} {u L : K}

set_option maxHeartbeats 2000000 in
theorem sixth (t : Jet 6 5 13 f g) (hf : f.natDegree ≤ 6) (hg : g.natDegree ≤ 7)
    (f1 : f.coeff 1 = 5*a) (f2 : f.coeff 2 = 10*a^2)
    (f3 : f.coeff 3 = 10*a^3+h) (f4 : f.coeff 4 = 5*a^4+x)
    (f5 : f.coeff 5 = a^5+y) (f6 : f.coeff 6 = z) : z = 0 := by
  have g0 : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,t.value]
  have f7 := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 7 by omega)
  have f8 := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 8 by omega)
  have f9 := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 9 by omega)
  have f10 := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 10 by omega)
  have f11 := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 11 by omega)
  have f12 := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 12 by omega)
  have g8 := coeff_eq_zero_of_natDegree_lt (show g.natDegree < 8 by omega)
  have g9 := coeff_eq_zero_of_natDegree_lt (show g.natDegree < 9 by omega)
  have g10 := coeff_eq_zero_of_natDegree_lt (show g.natDegree < 10 by omega)
  have g11 := coeff_eq_zero_of_natDegree_lt (show g.natDegree < 11 by omega)
  have g12 := coeff_eq_zero_of_natDegree_lt (show g.natDegree < 12 by omega)
  have h1 := t.recurrence 1 (by decide)
  have h2 := t.recurrence 2 (by decide)
  have h3 := t.recurrence 3 (by decide)
  have h4 := t.recurrence 4 (by decide)
  have h5 := t.recurrence 5 (by decide)
  have h6 := t.recurrence 6 (by decide)
  have h7 := t.recurrence 7 (by decide)
  have h8 := t.recurrence 8 (by decide)
  have h9 := t.recurrence 9 (by decide)
  have h10 := t.recurrence 10 (by decide)
  have h11 := t.recurrence 11 (by decide)
  have h12 := t.recurrence 12 (by decide)
  norm_num [Finset.sum_range_succ,g0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,
    g8,g9,g10,g11,g12] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have g1 : g.coeff 1 = 6*a := by linear_combination h1/5
  rw [g1] at h2 h3 h4 h5 h6 h7
  have g2 : g.coeff 2 = 15*a^2 := by linear_combination h2/10
  rw [g2] at h3 h4 h5 h6 h7 h8
  have g3 : g.coeff 3 = 2*(50*a^3+3*h)/5 := by linear_combination h3/15
  rw [g3] at h4 h5 h6 h7 h8 h9
  have g4 : g.coeff 4 = 3*(25*a^4+2*a*h+2*x)/5 := by linear_combination h4/20
  rw [g4] at h5 h6 h7 h8 h9 h10
  have g5 : g.coeff 5 = 6*(5*a^5+a*x+y)/5 := by linear_combination h5/25
  rw [g5] at h6 h7 h8 h9 h10 h11
  have g6 : g.coeff 6 = (25*a^6+30*a*y+30*z+3*h^2)/25 := by linear_combination h6/30
  rw [g6] at h7 h8 h9 h10 h12
  have g7 : g.coeff 7 = 6*(5*a*z-2*a*h^2+x*h)/25 := by linear_combination h7/35
  rw [g7] at h8 h9 h10 h11 h12
  apply eliminate (a := a) (h := h) (x := x) (y := y)
  · linear_combination -5*h8/24
  · linear_combination -25*h9/6
  · linear_combination -25*h10/6
  · linear_combination -25*h11/66
  · linear_combination -25*h12/6

theorem nonzero (t : Terminal 5 6 6 5 13 A B f g u L)
    (f1 : f.coeff 1 = 5*a) (f2 : f.coeff 2 = 10*a^2) : False := by
  have ha := t.small.low
  have hb := t.large.low
  obtain ⟨v,hv,he⟩ := t.bracket
  have hd := theta_le 6 5 f g
  rw [he,natDegree_C_mul hv,natDegree_X_pow] at hd
  have hf : f.natDegree = 6 := by omega
  have hn : f.coeff 6 ≠ 0 := by
    rw [← hf,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro hz; simp [hz] at hf)
  apply hn
  exact sixth t.jet hf.le (by omega) f1 f2 (h := f.coeff 3-10*a^3)
    (x := f.coeff 4-5*a^4) (y := f.coeff 5-a^5) (by ring) (by ring) (by ring) rfl

theorem residue (t : EndForm 5 6 6 5 A B u L) (hl : L ≠ 0)
    (hd : R.degree < 30) (hdiv : A ∣ X^3*B-R) : R.coeff 29 ≠ 0 := by
  obtain ⟨f,g,ht⟩ := t.compress hl (by decide) (by decide) (by decide) (q := 13) rfl
  obtain ⟨l,hq⟩ := jet_exists 1 3 (by decide : 0 < 5) ht.jet.base
  intro hz
  have he := ht.missing (j := 1) (d := 2) (p := 1) (w := 3) (by decide) (by decide)
    (by decide) rfl rfl hd hz (by simpa using hdiv) hq
  have h₁ := hq.first_coeff (by decide)
  have h₂ := hq.recurrence 2 (by decide)
  have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hq.value]
  norm_num [Finset.sum_range_succ,h₀,he] at h₁ h₂
  apply nonzero ht (a := l.coeff 1)
  · exact h₁.symm
  linear_combination -h₂/2-2*l.coeff 1*h₁

end J2.Six56

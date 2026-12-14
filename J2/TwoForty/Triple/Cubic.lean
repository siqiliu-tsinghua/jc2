module

public import J2.GD.TerminalValue

/-! # Two decisive coefficients of the cubic root of a quartic -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g h : Polynomial K} {x y z d u L : K}

structure Params (f : Polynomial K) (x y z d : K) : Prop where
  one : f.coeff 1 = 3*x
  two : f.coeff 2 = 3*x^2+3*y
  three : f.coeff 3 = x^3+6*x*y+z
  four : f.coeff 4 = d
  short : f.natDegree ≤ 4

theorem params (hf : f.natDegree ≤ 4) : ∃ x y z d, Params f x y z d := by
  let x := f.coeff 1/3
  let y := f.coeff 2/3-x^2
  exact ⟨x,y,f.coeff 3-(x^3+6*x*y),f.coeff 4,by unfold x;ring,
    by unfold y;ring,by ring,rfl,hf⟩

theorem Params.cube (w : Params f x y z d) (h₁ : Jet 1 3 4 f h) :
    h.coeff 1 = x ∧ h.coeff 2 = y ∧ 3*h.coeff 3 = z := by
  have h₀ : h.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h₁.value]
  have e₁ := h₁.recurrence 1 (by decide)
  have e₂ := h₁.recurrence 2 (by decide)
  have e₃ := h₁.recurrence 3 (by decide)
  norm_num [Finset.sum_range_succ,h₀,w.one,w.two,w.three] at e₁ e₂ e₃
  have ha : h.coeff 1 = x := e₁
  rw [ha] at e₂ e₃
  have hb : h.coeff 2 = y := by linear_combination e₂/6
  rw [hb] at e₃
  exact ⟨ha,hb,by linear_combination e₃/3⟩

structure Rows (g : Polynomial K) (x y z d : K) : Prop where
  one : g.coeff 1 = 4*x
  two : g.coeff 2 = 2*(3*x^2+2*y)
  three : g.coeff 3 = 4*(3*x^3+9*x*y+z)/3
  four : g.coeff 4 = (4*d+3*x^4+24*x^2*y+4*x*z+6*y^2)/3
  five : g.coeff 5 = 4*(d*x+3*x*y^2+y*z)/3
  six : g.coeff 6 = 2*(6*d*y-9*x^2*y^2-6*y^3+z^2)/9
  seven : d*z-3*x^2*y*z-3*x*y^3-x*z^2-3*y^2*z = 0
  nine : d*g.coeff 5 = 6*(x^3+6*x*y+z)*g.coeff 6
  full : g.coeff 6 ≠ 0

set_option maxHeartbeats 1000000 in
theorem Params.rows (w : Params f x y z d) (h₁ : Jet 4 3 10 f g) (hd : g.natDegree = 6) :
    Rows g x y z d := by
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h₁.value]
  have nz : g.coeff 6 ≠ 0 := by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro he;rw [he,natDegree_zero] at hd; contradiction)
  have e1 := h₁.recurrence 1 (by decide)
  have e2 := h₁.recurrence 2 (by decide)
  have e3 := h₁.recurrence 3 (by decide)
  have e4 := h₁.recurrence 4 (by decide)
  have e5 := h₁.recurrence 5 (by decide)
  have e6 := h₁.recurrence 6 (by decide)
  have e7 := h₁.recurrence 7 (by decide)
  have e9 := h₁.recurrence 9 (by decide)
  have f5 : f.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by have := w.short;omega)
  have f6 : f.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by have := w.short;omega)
  have f7 : f.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by have := w.short;omega)
  have f8 : f.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by have := w.short;omega)
  have f9 : f.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (by have := w.short;omega)
  have g7 : g.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have g8 : g.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have g9 : g.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [Finset.sum_range_succ,h₀,w.one,w.two,w.three,w.four,f5,f6,f7,f8,f9,g7,g8,g9]
    at e1 e2 e3 e4 e5 e6 e7 e9
  have h1 : g.coeff 1 = 4*x := by linear_combination e1/3
  rw [h1] at e2 e3 e4 e5
  have h2 : g.coeff 2 = 2*(3*x^2+2*y) := by linear_combination e2/6
  rw [h2] at e3 e4 e5 e6
  have h3 : g.coeff 3 = 4*(3*x^3+9*x*y+z)/3 := by linear_combination e3/9
  rw [h3] at e4 e5 e6 e7
  have h4 : g.coeff 4 = (4*d+3*x^4+24*x^2*y+4*x*z+6*y^2)/3 := by linear_combination e4/12
  rw [h4] at e5 e6
  have h5 : g.coeff 5 = 4*(d*x+3*x*y^2+y*z)/3 := by linear_combination e5/15
  rw [h5] at e6 e7
  have h6 : g.coeff 6 = 2*(6*d*y-9*x^2*y^2-6*y^3+z^2)/9 := by linear_combination e6/18
  rw [h6] at e7
  exact ⟨h1,h2,h3,h4,h5,h6,by linear_combination -3*e7/28,by linear_combination -e9,nz⟩

theorem Rows.second_ne (w : Rows g x y z d) : y ≠ 0 := by
  rintro rfl
  have h₆ := w.six
  have hz : z ≠ 0 := by
    intro h
    exact w.full (by simpa [h] using h₆)
  have he : d = x*z := mul_right_cancel₀ hz (by linear_combination w.seven)
  have h₉ := w.nine
  rw [w.five,h₆,he] at h₉
  exact pow_ne_zero 3 hz (by linear_combination -3*h₉/4)

theorem Rows.forced (w : Rows g x y z d) (hz : z = 0) : x = 0 := by
  subst z
  apply mul_right_cancel₀ (pow_ne_zero 3 w.second_ne)
  linear_combination -w.seven/3

variable {A B R : Polynomial K}

theorem data (w : Terminal 3 4 3 2 10 A B f g u L) :
    ∃ x y z d, Params f x y z d ∧ Rows g x y z d := by
  obtain ⟨t,ht,he⟩ := w.bracket
  have hh := theta_le 4 3 f g
  rw [he,natDegree_C_mul ht,natDegree_X_pow] at hh
  have hf := w.small.low
  have hg := w.large.low
  obtain ⟨x,y,z,d,hp⟩ := params (f := f) (by omega)
  exact ⟨x,y,z,d,hp,hp.rows w.jet (by omega)⟩

theorem nonzero (w : EndForm 3 4 3 2 A B u L) (hn : L ≠ 0)
    (hd : R.degree < 9) (hz : R.coeff 8 = 0) (hr : A ∣ B-R) : False := by
  obtain ⟨f,g,m⟩ := w.compress hn (by decide) (by decide) (by decide) (q := 10) rfl
  obtain ⟨x,y,z,d,hp,hs⟩ := data m
  obtain ⟨l,hl⟩ := jet_exists 1 4 (by decide : 0 < 3) m.jet.base
  have he := m.missing (j := 1) (p := 1) (w := 0) (d := 2) (by decide) (by decide)
    (by decide) rfl rfl hd hz (by simpa using hr) (hl.lower (by decide))
  exact hs.second_ne ((hp.cube hl).2.1.symm.trans he)

omit [CharZero K] in
theorem reflect_row {m i : ℕ} (h : Reflected 2 m A u f) (hi : i*2 ≤ m) :
    A.coeff (m-i*2) = u*f.coeff i := by
  have he := congrArg (fun W : K[X] => W.coeff (i*2)) h.eqn
  rw [coeff_reflect,revAt_le hi,coeff_C_mul,coeff_expand_mul (by decide)] at he
  exact he

theorem step_four (w : EndForm 3 4 3 2 A B u L) (hn : L ≠ 0)
    (hd : R.degree < 9) (hz : R.coeff 8 = 0) (hr : A ∣ X^2*B-R) :
    EndForm 3 4 3 4 A B u L := by
  obtain ⟨f,g,m⟩ := w.compress hn (by decide) (by decide) (by decide) (q := 10) rfl
  obtain ⟨x,y,z,d,hp,hs⟩ := data m
  obtain ⟨l,hl⟩ := jet_exists 1 4 (by decide : 0 < 3) m.jet.base
  have he := m.missing (j := 1) (p := 1) (w := 2) (d := 3) (by decide) (by decide)
    (by decide) rfl rfl hd hz (by simpa using hr) hl
  have he' : z = 0 := (hp.cube hl).2.2.symm.trans (by rw [he,mul_zero])
  have hx := hs.forced he'
  refine ⟨w.da,w.db,w.leadA,w.leadB,?_,?_,w.eqn⟩
  · intro i hi hi'
    by_cases hh : ¬2 ∣ 3*3-i
    · exact w.first i hi hh
    have : i = 7 ∨ i = 3 := by omega
    rcases this with rfl|rfl
    · exact (reflect_row m.small (i := 1) (by decide)).trans (by simp [hp.one,hx])
    exact (reflect_row m.small (i := 3) (by decide)).trans (by simp [hp.three,hx,he'])
  · intro i hi hi'
    by_cases hh : ¬2 ∣ 4*3-i
    · exact w.second i hi hh
    have : i = 10 ∨ i = 6 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact (reflect_row m.large (i := 1) (by decide)).trans (by simp [hs.one,hx])
    · exact (reflect_row m.large (i := 3) (by decide)).trans (by simp [hs.three,hx,he'])
    exact (reflect_row m.large (i := 5) (by decide)).trans (by simp [hs.five,hx,he'])

end J2.TwoForty.First

module

public import J2.GD.Swapped
public import J2.GD.TerminalValue
public import J2.GD.Jet.Quadratic
public import J2.Residue.Amplitude

/-! # Seventh-order contact on the two remaining pairs of terminal orbits -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Seventh
open Polynomial GD Residue

variable {K : Type*} [Field K] [CharZero K]
    {A B f g : K[X]} {u J v L : K}

/-- The two compressed polynomials have degrees three and four.
The scale t is the amplitude divided by the leading unit. -/
structure Rows (r t b c y z w : K) : Prop where
  second : 2*r*y = r*(r+1)*t^2 + 2*(r+1)*b
  third : 3*r*z = (1-r)*r*t*y + (r+2)*b*(r+1)*t + 3*(r+1)*c
  fourth : 4*r*w = (1-2*r)*r*t*z + 2*b*y + (2*r+3)*c*(r+1)*t
  fifth : 0 = (1-3*r)*r*t*w + (2-r)*b*z + (r+3)*c*y
  sixth : 0 = (2-2*r)*b*w + 3*c*z

variable {n k e : ℕ} {r t b c y z w : K}

theorem rows (h : Jet (n+1) n 7 f g) (hf : f.natDegree ≤ 3)
    (hg : g.natDegree ≤ 4) (ha : f.coeff 1 = n*t) :
    Rows (n:K) t (f.coeff 2) (f.coeff 3) (g.coeff 2) (g.coeff 3) (g.coeff 4) := by
  have hx : g.coeff 1 = ((n:K)+1)*t := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.den.ne' : (n:K) ≠ 0)
    rw [h.first_coeff (by decide),ha,Nat.cast_add,Nat.cast_one]
    ring
  have hz : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have h2 := h.recurrence 2 (by decide)
  have h3 := h.recurrence 3 (by decide)
  have h4 := h.recurrence 4 (by decide)
  have h5 := h.recurrence 5 (by decide)
  have h6 := h.recurrence 6 (by decide)
  have hf4 := coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by decide : 3 < 4))
  have hf5 := coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by decide : 3 < 5))
  have hf6 := coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by decide : 3 < 6))
  have hg5 := coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by decide : 4 < 5))
  have hg6 := coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by decide : 4 < 6))
  norm_num [Finset.sum_range_succ,hz,hx,ha,hf4,hf5,hf6,hg5,hg6] at h2 h3 h4 h5 h6
  constructor
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination h5
  · linear_combination h6

theorem Rows.scale (h : Rows r t b c y z w) (hr : r ≠ 0) (hs : r+1 ≠ 0)
    (hc : c ≠ 0) (hw : w ≠ 0) : t ≠ 0 := by
  rintro rfl
  have h₂ := h.second
  have h₃ := h.third
  have h₄ := h.fourth
  have h₅ := h.fifth
  have hb : b = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hs hc)
    linear_combination (-r*h₅ - (2-r)*b*h₃/3 - (r+3)*c*h₂/2)/5
  apply hw
  apply mul_left_cancel₀ hr
  rw [hb] at h₄
  linear_combination h₄/4

omit [CharZero K] in
theorem Rows.normalize (h : Rows r t b c y z w) (ht : t ≠ 0) :
    Rows r 1 (b/t^2) (c/t^3) (y/t^2) (z/t^3) (w/t^4) := by
  constructor
  · field_simp
    linear_combination h.second
  · field_simp
    linear_combination h.third
  · field_simp
    linear_combination h.fourth
  · field_simp
    linear_combination h.fifth
  · field_simp
    linear_combination h.sixth

theorem amplitude (h : Terminal n (n+1) k (k+1) 7 A B f g u L)
    (ha : Amplitude A B v) :
    f.coeff 1 = n * (v/u) := by
  obtain ⟨R,hR,hr,hdiv⟩ := ha
  rw [h.da] at hR
  rw [← coeff_natDegree,h.da] at hr
  obtain ⟨l,hl⟩ := jet_exists 1 2 h.rp h.jet.base
  have hv := h.coefficient (j := 1) (d := 1) (p := 1) (w := 0) (by decide)
    (by decide) (by decide) (by omega) (by ring) (by
      rw [one_mul,degree_lt_iff_coeff_zero]
      exact fun i hi => coeff_eq_zero_of_natDegree_lt (hR.trans_le hi))
    (by simpa using hr) (by simpa using hdiv) hl
  have hh := hl.first_coeff (by decide)
  rw [Nat.cast_one,one_mul] at hh
  rw [← hh]
  congr 1
  rw [eq_div_iff h.unit]
  apply mul_left_cancel₀ (pow_ne_zero n h.unit)
  rw [pow_one,pow_one,pow_succ] at hv
  linear_combination hv

theorem normalized (h : Terminal n (n+1) k (k+1) 7 A B f g u L)
    (ha : Amplitude A B v) (hl : L ≠ 0)
    (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 4)
    (he : (k+1)*7+1 = n*k+(n+1)*k) :
    v ≠ 0 ∧ ∃ b c y z w : K, Rows (n:K) 1 b c y z w ∧
      L = ((n+1:K)*3-n*4)*c*w*(v/u)^7*(u^n*u^(n+1)*(k+1)) := by
  have hh := h.high hf hg rfl he
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.unit) (pow_ne_zero _ h.unit))
    (Nat.cast_ne_zero.mpr h.bp.ne'))] at hh
  have hc : f.coeff 3 ≠ 0 := by intro hz; simp [hz] at hh; exact hl hh.symm
  have hw : g.coeff 4 ≠ 0 := by intro hz; simp [hz] at hh; exact hl hh.symm
  have H := rows h.jet hf hg (amplitude h ha)
  have ht := H.scale (Nat.cast_ne_zero.mpr h.rp.ne') (by exact_mod_cast (Nat.succ_ne_zero n)) hc hw
  refine ⟨fun hv => ht (by rw [hv,zero_div]),_,_,_,_,_,H.normalize ht,?_⟩
  rw [← hh]
  push_cast
  field_simp [ht,h.unit,show v ≠ 0 from fun hv => ht (by rw [hv,zero_div])]

def doubleEq (b : K) := 4*b^5 - 170*b^4 + 2950*b^3 - 26175*b^2 + 118500*b - 217875

def doubleWt (b : K) := b^4 - 32*b^3 + 405*b^2 - 2370*b + 5325

def fourEq (b : K) := 25*b^5 - 675*b^4 + 7400*b^3 - 41160*b^2 + 115920*b - 131824

def fourWt (b : K) := 25*b^4 - 520*b^3 + 4200*b^2 - 15456*b + 21648

theorem double_rows (h : Rows 5 1 b c y z w) :
    doubleEq b = 0 ∧ 25*c*w = 28*doubleWt b := by
  obtain ⟨h₂,h₃,h₄,h₅,h₆⟩ := h
  have hy : y = 3*(2*b+5)/5 := by linear_combination h₂/10
  subst y
  have hz : z = 2*(3*b+3*c-10)/5 := by linear_combination h₃/15
  subst z
  have hw : w = 3*(b^2-20*b+10*c+75)/25 := by linear_combination h₄/20
  subst w
  have ha : -2*b^2+b*c+30*b-10*c-105 = 0 := by linear_combination -h₅/6
  have hb : -4*b^3+80*b^2-25*b*c-300*b+15*c^2-50*c = 0 := by
    linear_combination -25*h₆/6
  unfold doubleEq doubleWt
  constructor
  · linear_combination 5*(b^2+3*b*c-50*b-30*c+415)*ha - (b-10)^2*hb
  · linear_combination (-32*b-105*c+1420)*ha + (7*b-68)*hb

theorem four_rows (h : Rows 4 1 b c y z w) :
    fourEq b = 0 ∧ 64*c*w = 7*fourWt b := by
  obtain ⟨h₂,h₃,h₄,h₅,h₆⟩ := h
  have hy : y = 5*(b+2)/4 := by linear_combination h₂/8
  subst y
  have hz : z = 5*(b+c-2)/4 := by linear_combination h₃/12
  subst z
  have hw : w = 5*(b^2-12*b+8*c+28)/32 := by linear_combination h₄/16
  subst w
  have ha : -15*b^2+10*b*c+140*b-60*c-308 = 0 := by linear_combination -8*h₅/5
  have hb : -b^3+12*b^2-4*b*c-28*b+4*c^2-8*c = 0 := by linear_combination -16*h₆/15
  unfold fourEq fourWt
  constructor
  · linear_combination (5*b^2+10*b*c-100*b-60*c+428)*ha - 25*(b-6)^2*hb
  · linear_combination -2*(17*b+35*c-246)*ha + 5*(35*b-206)*hb

def DoubleLaw (J u v : K) : Prop :=
  v ≠ 0 ∧ ∃ b : K, doubleEq b = 0 ∧ 25*J = -56*doubleWt b*v^7*u^4

def FourLaw (J u v : K) : Prop :=
  v ≠ 0 ∧ ∃ b : K, fourEq b = 0 ∧ 32*J = -7*fourWt b*v^7*u^2

theorem double (h : EndForm 5 6 2 3 A B u (3*J)) (hj : J ≠ 0) (hv : Amplitude A B v) :
    DoubleLaw J u v := by
  have hl : 3*J ≠ 0 := by simp [hj]
  obtain ⟨f,g,H⟩ := h.compress hl (by decide) (by decide) (by decide) (q := 7) rfl
  obtain ⟨hn,b,c,y,z,w,hb,he⟩ := normalized H hv hl
    (by have := H.small.low; omega) (by have := H.large.low; omega) rfl
  norm_num at hb he
  obtain ⟨h₁,h₂⟩ := double_rows hb
  refine ⟨hn,b,h₁,?_⟩
  have hu := H.unit
  field_simp at he
  linear_combination 25*he - 2*v^7*u^4*h₂

theorem four (h : EndForm 4 5 4 5 A B u (5*J/2)) (hj : J ≠ 0) (hv : Amplitude A B v) :
    FourLaw J u v := by
  have hl : 5*J/2 ≠ 0 := by simp [hj]
  obtain ⟨f,g,H⟩ := h.compress hl (by decide) (by decide) (by decide) (q := 7) rfl
  obtain ⟨hn,b,c,y,z,w,hb,he⟩ := normalized H hv hl
    (by have := H.small.low; omega) (by have := H.large.low; omega) rfl
  norm_num at hb he
  obtain ⟨h₁,h₂⟩ := four_rows hb
  refine ⟨hn,b,h₁,?_⟩
  have hu := H.unit
  field_simp at he
  linear_combination 32*he - v^7*u^2*h₂

end J2.ThreeNinetyOne.Seventh

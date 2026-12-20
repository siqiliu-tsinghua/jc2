module

public import J2.TriplePair392.Peak

/-! # Reduction of the leading edge to a quintic -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open scoped Classical

variable {K : Type*} [Field K] {x y z u v w r s a b c d t κ η : K}

def quint (x : K) : K :=
  4*x^5 - 165*x^4 + 2675*x^3 - 21400*x^2 + 84750*x - 133250

def cp (x : K) : K := -8*x^4/25 + 54*x^3/5 - 133*x^2 + 716*x - 1430

def bq (x : K) : K := 7*x/5 + 7

def cq (x : K) : K := 7*cp x/5 + 14*x/5 - 7

def dq (x : K) : K := 14*cp x/5 + 7*x^2/25 - 21*x/5 + 14

def flux (x : K) : K := -2*cp x*dq x

structure Corner (p q : Row K) (x : K) : Prop where
  root : quint x = 0
  pa : p 7 1 = 5
  pb : p 4 2 = x
  pc : p 1 3 = cp x
  qa : q 11 1 = 7
  qb : q 8 2 = bq x
  qc : q 5 3 = cq x
  qd : q 2 4 = dq x

variable [CharZero K] {p q : Row K}

private theorem root_of_corner
    (f : -28*c*x + 210*c + 42*x^2 - 560*x + 1820 = 0)
    (g : -84*c^2/5 + 84*c + 84*x^3/25 - 252*x^2/5 + 168*x = 0) :
    quint x = 0 ∧ c = cp x := by
  have h : quint x = 0 := by
    unfold quint
    linear_combination
      (25/16464)*(-2352*c*x/5 + 3528*c - 3528*x^2/5 + 11760*x - 48216)*f +
      (25/16464)*(210 - 28*x)^2*g
  refine ⟨h, ?_⟩
  unfold quint at h
  unfold cp
  linear_combination
    (-16*x^4/875 + 108*x^3/175 - 38*x^2/5 + 1429*x/35 - 1137/14)*f +
    (-16*c/125 + 24*x/125 - 28/25)*h

theorem Edge.corner (h : Edge p q κ η) (ha : p 7 1 = 5) (hb : p 4 2 = x) :
    Corner p q x ∧ κ = flux x := by
  have h1 := h.eq20_1
  have h2 := h.eq17_2
  have h3 := h.eq14_3
  have h4 := h.eq11_4
  have h5 := h.eq8_5
  have h6 := h.eq5_6
  rw [ha] at h1 h2 h3 h4 h5
  rw [hb] at h2 h3 h4 h5 h6
  have a : q 11 1 = 7 := by linear_combination h1 / 10
  rw [a] at h2 h3 h4
  have b : q 8 2 = 7*x/5 + 7 := by linear_combination h2 / 20
  rw [b] at h3 h4 h5
  have c : q 5 3 = 7*p 1 3/5 + 14*x/5 - 7 := by linear_combination h3 / 30
  rw [c] at h4 h5 h6
  have d : q 2 4 = 14*p 1 3/5 + 7*x^2/25 - 21*x/5 + 14 := by
    linear_combination h4 / 40
  rw [d] at h5 h6
  obtain ⟨hx,hc⟩ := root_of_corner (x := x) (c := p 1 3)
    (by linear_combination h5) (by linear_combination h6)
  rw [hc] at c d
  exact ⟨⟨hx,ha,hb,hc,a,b,c,d⟩, by rw [← h.eq2_7,hc,d]; rfl⟩

structure EndData (p q : Row K) (x u v : K) : Prop extends
    Edge p q (flux x) (-7*flux x*u^2), Corner p q x where
  pm : p 7 (-1) = 5*(u*v)
  qm : q 11 (-1) = 7*(u*v)

theorem Edge.normalize (h : Edge p q κ (-7*κ)) (hu : u ≠ 0)
    (ha : p 7 1 = 5*u) (hb : p 7 (-1) = 5*v) (hc : q 11 (-1) = 7*v) :
    ∃ x, EndData (weight u⁻¹ p) (weight u⁻¹ q) x u v ∧ κ = flux x*u^7 := by
  have s := h.weighted (inv_ne_zero hu)
  obtain ⟨t,r⟩ := s.corner (by simp [weight,ha,hu]) rfl
  refine ⟨_, ⟨?_,t,?_,?_⟩, ?_⟩
  · rw [← r,show -7*(κ*(u⁻¹)^7)*u^2 = -7*κ*(u⁻¹)^5 by field_simp]
    exact s
  · simp [weight,hb]; ring
  · simp [weight,hc]; ring
  · rw [← r]; field_simp

end J2.TriplePair392

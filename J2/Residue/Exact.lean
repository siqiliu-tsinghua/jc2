module

public import J2.Residue.Derivative
public import J2.GD.Orders
public import J2.GD.Positive.Theta

/-! # One degree saved at every finite pole of a rational derivative -/

@[expose] public section
noncomputable section
namespace J2.Residue.ExactDerivative
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {r d f g H : Polynomial K} {z : K}

theorem pole_order (hf : f ≠ 0) (hg : g ≠ 0)
    (h : f.rootMultiplicity z < g.rootMultiplicity z) :
    (derivative f*g-f*derivative g).rootMultiplicity z+1 =
      f.rootMultiplicity z + g.rootMultiplicity z := by
  obtain ⟨a,ha,ha'⟩ := order_factor hf z
  obtain ⟨b,hb,hb'⟩ := order_factor hg z
  let i := f.rootMultiplicity z
  let j := g.rootMultiplicity z
  let L := X-C z
  let U := (i*a+L*derivative a)*b-a*(j*b+L*derivative b)
  have hn : U.eval z ≠ 0 := by
    have hu : U.eval z = ((i:K)-j)*a.eval z*b.eval z := by simp [U,L]; ring
    rw [hu]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.ne)) ha') hb'
  have he : L*(derivative f*g-f*derivative g) = L^(i+j)*U := by
    have hx : L*derivative f = L^i*(i*a+L*derivative a) := at_order_derivative ha
    have hy : L*derivative g = L^j*(j*b+L*derivative b) := at_order_derivative hb
    rw [mul_sub,← mul_assoc,mul_left_comm L f,hx,hy,pow_add]
    change f = L^i*a at ha
    change g = L^j*b at hb
    rw [ha,hb]; unfold U; ring
  have hL : L ≠ 0 := X_sub_C_ne_zero z
  have hp := mul_ne_zero (pow_ne_zero (i+j) hL) (show U ≠ 0 from fun e => hn (by simp [e]))
  have hw := congrArg (rootMultiplicity z) he
  rw [rootMultiplicity_mul (he.trans_ne hp),rootMultiplicity_mul hp,order_pow hL,
    show L.rootMultiplicity z = 1 from rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero hn,mul_one,add_zero,add_comm 1] at hw
  exact hw

theorem large_degree (hf : f ≠ 0) (hg : g ≠ 0)
    (he : f.natDegree ≠ g.natDegree) (hw : derivative f*g-f*derivative g ≠ 0) :
    f.natDegree + g.natDegree ≤ (derivative f*g-f*derivative g).natDegree + 1 := by
  have ht : (GD.theta 1 1 f g).coeff (f.natDegree+g.natDegree) ≠ 0 := by
    rw [GD.theta_top,Nat.cast_one,one_mul,one_mul]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he))
      (leadingCoeff_ne_zero.mpr hf)) (leadingCoeff_ne_zero.mpr hg)
  have hl := le_natDegree_of_ne_zero ht
  rwa [GD.theta_eq,Nat.cast_one,one_mul,one_mul,mul_comm g,natDegree_X_mul hw] at hl

omit [CharZero K] in
theorem cancel (h : ExactDerivative r d) (hr : r ≠ 0) :
    ∃ f g : Polynomial K, g ≠ 0 ∧ f.natDegree ≠ g.natDegree ∧
      (derivative f*g-f*derivative g)*d = r*g^2 := by
  obtain ⟨f,g,hg,he⟩ := h
  by_cases hn : f.natDegree = g.natDegree
  · let c := f.leadingCoeff / g.leadingCoeff
    let p := f-C c*g
    have hh : (derivative p*g-p*derivative g)*d = r*g^2 := by
      unfold p
      rw [map_sub,derivative_mul,derivative_C]
      linear_combination he
    refine ⟨p,g,hg,?_,hh⟩
    have hp : p ≠ 0 := by
      intro hz
      simp [hz,hr,hg] at hh
    intro hx
    apply leadingCoeff_ne_zero.mpr hp
    rw [← coeff_natDegree,hx]
    change (f-C c*g).coeff g.natDegree = 0
    rw [coeff_sub,coeff_C_mul,coeff_natDegree,← hn,coeff_natDegree]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hg)).symm
  exact ⟨f,g,hg,hn,he⟩

/-- Bound the degree at infinity by any common multiple of the pole bounds.
This version also works if the allowed order at a point is a fraction of
its multiplicity in a fixed polynomial. -/
theorem weighted_degree [IsAlgClosed K] (h : ExactDerivative r d) (hr : r ≠ 0) (hh : H ≠ 0)
    (n : ℕ) (ho : ∀ t : K, n*d.rootMultiplicity t ≤
      n*(r.rootMultiplicity t+1) + H.rootMultiplicity t) :
    n*d.natDegree ≤ n*(r.natDegree+1) + H.natDegree := by
  obtain ⟨f,g,hg,hn,he⟩ := h.cancel hr
  have h₁ := mul_ne_zero hr (pow_ne_zero 2 hg)
  have h₂ := he.trans_ne h₁
  have hw := left_ne_zero_of_mul h₂
  have hd := right_ne_zero_of_mul h₂
  have hf : f ≠ 0 := fun hz => hw (by simp [hz])
  have h₃ := mul_ne_zero (pow_ne_zero n hf) hh
  have hv : g^n ∣ f^n*H := by
    apply GD.dvd_of_orders (pow_ne_zero n hg)
    intro t
    rw [rootMultiplicity_mul h₃,order_pow hg,order_pow hf]
    rcases lt_or_ge (f.rootMultiplicity t) (g.rootMultiplicity t) with ht|ht
    · have hl := pole_order hf hg ht
      have hx := congrArg (rootMultiplicity t) he
      rw [rootMultiplicity_mul h₂,rootMultiplicity_mul h₁,order_pow hg] at hx
      have hv : d.rootMultiplicity t + f.rootMultiplicity t =
          r.rootMultiplicity t+1 + g.rootMultiplicity t := by omega
      have hm := congrArg (n*·) hv
      rw [mul_add,mul_add n (_+1)] at hm
      have := ho t
      omega
    exact (Nat.mul_le_mul_left n ht).trans (Nat.le_add_right _ _)
  have hl := natDegree_le_of_dvd hv h₃
  rw [natDegree_mul (pow_ne_zero n hf) hh,natDegree_pow,natDegree_pow] at hl
  have hs := congrArg natDegree he
  rw [natDegree_mul hw hd,natDegree_mul hr (pow_ne_zero 2 hg),natDegree_pow] at hs
  have h₄ := large_degree hf hg hn hw
  have hv : d.natDegree + f.natDegree ≤ r.natDegree+1 + g.natDegree := by omega
  have hm := Nat.mul_le_mul_left n hv
  rw [mul_add,mul_add n (_+1)] at hm
  omega

theorem degree [IsAlgClosed K] (h : ExactDerivative r d) (hr : r ≠ 0) (hh : H ≠ 0)
    (ho : ∀ t : K, d.rootMultiplicity t ≤ r.rootMultiplicity t + 1 + H.rootMultiplicity t) :
    d.natDegree ≤ r.natDegree + 1 + H.natDegree := by
  simpa using h.weighted_degree hr hh 1 (by simpa using ho)

end J2.Residue.ExactDerivative

module

public import J2.Poles.Angle
public import J2.Cover.Single

/-! # The threefold root of the (84,210) pair -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Triple
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {A B T : Polynomial K}
    {a b d e u v L l m : K}

theorem scalar (hu : u ≠ 0) (hL : L ≠ 0) (h₀ : -5*a*e = L)
    (h₁ : 3*a*b = 4*u^2*d) (h₂ : 5*a*u^5 = 2*u^2*b)
    (h₃ : d-v*u^2 = a*l) (h₄ : b = u^2*l+a*m) (h₅ : u^5 = u^2*m) : v ≠ 0 := by
  have ha : a ≠ 0 := by intro he; exact hL (by rw [← h₀,he]; ring)
  have hm : m = u^3 := by apply mul_left_cancel₀ (pow_ne_zero 2 hu); linear_combination -h₅
  subst m
  have he : 5*a*u^3 = 2*b := by apply mul_left_cancel₀ (pow_ne_zero 2 hu); linear_combination h₂
  rintro rfl
  have hh : 3*b = 4*u^2*l := by
    apply mul_left_cancel₀ ha
    linear_combination h₁+4*u^2*h₃
  apply mul_ne_zero ha (pow_ne_zero 3 hu)
  linear_combination (-8*h₄+2*hh-he)/3

set_option maxHeartbeats 700000 in
theorem nonzero (h : EndForm 2 5 3 5 A B u L) (hu : u ≠ 0) (hL : L ≠ 0)
    (hd : T.degree < 6) (hr : T.coeff 5 = v*A.coeff 6) (hv : A ∣ B-T) : v ≠ 0 := by
  obtain ⟨W,hW⟩ := hv
  have hw := Square.quotient_bound (m := 6) h.da (by decide) (n := 9) h.db hd hW
  have hw' (j : ℕ) (hj : 9 < j) : W.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ha (j : ℕ) (h₁ : j ≠ 1) (h₆ : j ≠ 6) : A.coeff j = 0 := by
    rcases le_or_gt j 6 with h'|h'
    · exact h.first j h' (by omega)
    exact coeff_eq_zero_of_natDegree_lt (h.da.trans_lt h')
  have hA : A.coeff 6 = u^2 := h.leadA
  have hB : B.coeff 15 = u^5 := h.leadB
  have ht := (degree_lt_iff_coeff_zero T 6).mp hd
  have he : 2*A*derivative B-5*derivative A*B = C L := by simpa using h.eqn
  have h₀ := congrArg (fun p => coeff p 0) he
  have h₁ := congrArg (fun p => coeff p 10) he
  have h₂ := congrArg (fun p => coeff p 15) he
  have h₃ := congrArg (fun p => coeff p 5) hW
  have h₄ := congrArg (fun p => coeff p 10) hW
  have h₅ := congrArg (fun p => coeff p 15) hW
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,
    Finset.sum_range_succ] at h₀ h₁ h₂ h₃ h₄ h₅
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  simp (disch := decide) only [ha,hA,hB,hw',ht,hr,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    at h₀ h₁ h₂ h₃ h₄ h₅
  apply scalar (a := A.coeff 1) (e := B.coeff 0) (b := B.coeff 10) (d := B.coeff 5)
    (l := W.coeff 4) (m := W.coeff 9) hu hL
  · linear_combination h₀
  · linear_combination h₁/5
  · linear_combination h₂/5
  · linear_combination h₃
  · linear_combination h₄
  · linear_combination h₅

variable [IsAlgClosed K] {P Q H R : Plane K} {f : Polynomial K} {z J : K}

theorem column (h : Data 2 5 14 6 7 8 P Q R f J) (hn : z ≠ 0)
    (hz : f.rootMultiplicity z = 3) (h₀ : 0 < f.rootMultiplicity 0)
    (hl : ∀ a : K, a ≠ z → f.rootMultiplicity a ≤ 2) : False := by
  have hr := h.vanish (E := 84) (F := 210) (i := 46) (u := 130)
    (by decide) rfl rfl (by decide) rfl (by decide)
  have hv := h.isolate_below hz hn (by decide) h₀ hl (i := 46) (N := 120)
    (by decide) (by intro j h₁ h₂; constructor <;> omega)
  obtain ⟨G,hG,hg⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hG
  obtain ⟨A,B,T,form,hT,ht,hd⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (a := 23) (b := 5) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hG hv
  norm_num at form
  exact nonzero form hg (mul_ne_zero (by norm_num) h.jn) hT ht hd hr

theorem exclude (h : Branch P Q H z 42 2 5 35 7 7 1 14 6 3) : False := by
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h (γ := 8) rfl rfl
  obtain ⟨hz,hl⟩ := Cover.single h (l := 2) (by decide) (by
    rw [show (Sieve.Edge.mk 35 7 7 1 14 6 3).corners 2 5 = [(0,[3,2])] by decide +kernel]
    simp)
  exact column g (pow_ne_zero _ h.root_ne) hz (Cover.positive_zero h).1 hl

end J2.TwoTen.Triple

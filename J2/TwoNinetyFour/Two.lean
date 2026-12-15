module

public import J2.TwoNinetyFour.Fifth
public import J2.TwoNinetyFour.Clock
public import J2.Residue.Select
public import J2.Cover.Orbit
public import J2.Poles.Forced

/-! # Separating the two possible quintuple residues in the coefficient of order sixteen -/

@[expose] public section
noncomputable section
namespace J2.TwoNinetyFour
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R : Plane K} {f g M : Polynomial K} {J z w v : K}

theorem at_five (h : Face 2 3 14 6 14 P Q f J)
    (hz : f.rootMultiplicity z = 5) (hf : f = (X-C z)^5*g)
    (hv : Value (center z P) (center z Q) 10 96 16 v) :
    4*v^4*g.eval z = -J := by
  obtain ⟨A,B,D,t,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (a := 8) (b := 3) (d := 2)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hf hv
  norm_num at t
  exact amplitude t h.jn hd hr ht

theorem two (h : Face 2 3 14 6 14 P Q f J)
    (hz : f.rootMultiplicity z = 5) (hw : f.rootMultiplicity w = 5) (hn : z ≠ w)
    (hf : f = (X-C z)^5*((X-C w)^5*M)) (hm : M.natDegree = 4)
    (hu : Value (center z P) (center z Q) 10 96 16 v)
    (hv : Value (center w P) (center w Q) 10 96 16 (-v)) : False := by
  obtain ⟨S,hs⟩ := h.clock
  have h₁ := at_five h hz hf hu
  have h₂ := at_five h hw (hf.trans (mul_left_comm ..)) hv
  simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C] at h₁ h₂
  have ha : 4*v^4*(z-w)^5 ≠ 0 := by
    rw [← mul_assoc] at h₁
    exact left_ne_zero_of_mul (h₁.trans_ne (neg_ne_zero.mpr h.jn))
  apply opposite hs hn hf hm
  · intro he
    rw [he,mul_zero,mul_zero] at h₂
    exact neg_ne_zero.mpr h.jn h₂.symm
  apply mul_left_cancel₀ ha
  linear_combination h₁-h₂

theorem nonzero (h : Face 2 3 14 6 14 P Q f J)
    (hz : f.rootMultiplicity z = 5) (ho : ∀ t, f.rootMultiplicity t ≤ 2 ∨ f.rootMultiplicity t = 5)
    (hr : Piece P Q T R 28 96) (hb : border T = border P) : entry R 16 27 ≠ 0 := by
  intro he
  obtain ⟨g,U,W,v,hg,hd,hg₀,hf,hw,hu,hv,ha⟩ :=
    hr.at_root (hb.trans h.first) h.monic h.degree hz (by decide) (by decide)
      (by decide) (by decide : 16 < 96)
  have hn : v ≠ 0 := by
    intro hx
    have hh := at_five h hz hf hv
    simp [hx,h.jn] at hh
  have he' : entry W 16 17 = -v := by
    rw [he] at ha
    exact eq_neg_of_add_eq_zero_right ha.symm
  have hh (t : K) : g.rootMultiplicity t ≤ 2 ∨ g.rootMultiplicity t = 5 := by
    by_cases ht : t = z
    · rw [ht,rootMultiplicity_eq_zero hg₀]; omega
    have hf' := ho t
    rw [hf,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hg.ne_zero),rootMultiplicity_eq_zero
      (by simp [IsRoot,sub_ne_zero.mpr ht]),zero_add] at hf'
    exact hf'
  obtain ⟨w,k,A,B,hk,_,ht,hk',hw',hb',hne⟩ :=
    hw.local_pole (by decide) (by decide : 16 < 96) (he'.trans_ne (neg_ne_zero.mpr hn))
  rw [hu,order_pow hg.ne_zero] at ht
  have ho' : g.rootMultiplicity w = 5 := by
    rcases hh w with hl|hl
    · have := hw'.weight hk hb' (by decide : 16+2*(2*14) < 96) hne
        (h.source.centered w) (by omega)
      omega
    exact hl
  rw [h.first,order_pow h.monic.ne_zero] at hk'
  have hz' : f.rootMultiplicity w = 5 := by omega
  have hzw : z ≠ w := by
    rintro rfl
    rw [rootMultiplicity_eq_zero hg₀] at ho'
    omega
  have hw'' : Value (center w P) (center w Q) 10 96 16 (-v) := by
    rw [← he']
    refine hw.select (by rw [hu,order_pow hg.ne_zero,ho']) (by decide) (by decide)
      (by decide) h.source ?_
    intro t ht _
    have := Cover.two_orders hg.ne_zero ht
    have := hh t
    rw [hu,order_pow hg.ne_zero]
    constructor <;> omega
  obtain ⟨M,hm,hM⟩ := order_factor hg.ne_zero w
  rw [ho'] at hm
  rw [hm,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
    (show M ≠ 0 by rintro rfl; exact hM eval_zero),natDegree_pow,natDegree_X_sub_C] at hd
  rw [hm] at hf
  exact two h hz hz' hzw hf (by omega) hv hw''

end J2.TwoNinetyFour

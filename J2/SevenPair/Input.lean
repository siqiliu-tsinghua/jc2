module

public import J2.SevenPair.FirstOrder
public import J2.SevenPair.Compare

/-! # The pole and cubic alternatives at the two actual angles -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}
variable {σ τ : ℕ → K}
open OneSixtyFive.Seven Check

open Angle

/-- Either the sixth residue canceled or the two low-moment equations hold. -/
structure Input (r X Y u : K) : Prop where
  left : Horner.val X phi = 0
  right : Horner.val Y phi = 0
  source : sameSource X Y r u
  alternative : pole X Y r u = 0 ∨ cubic X Y r u = 0

def ratio (a : K) := 1+a⁻¹

theorem Linear.ratio_ne (d : Linear f a) : ratio a ≠ 0 := by
  have ha : a ≠ 0 := by simpa using d.left
  have hb : 1+a ≠ 0 := by simpa using d.right
  rw [ratio,← div_self ha,← one_div,← add_div]
  exact div_ne_zero (by rwa [add_comm]) ha

theorem Linear.lead_ratio (d : Linear f a) :
    leadUnit a 1 1 = -ratio a*leadUnit a 0 (-1) := by
  have ha : a ≠ 0 := by simpa using d.left
  simp only [leadUnit,ratio]
  field_simp
  ring

theorem Linear.jet_left (d : Linear f a) :
    jet a 0 (-1)/leadUnit a 0 (-1) = ratio a-8 := by
  have ha : a ≠ 0 := by simpa using d.left
  simp only [leadUnit,jet,ratio,zero_add,neg_mul,one_mul]
  field_simp
  ring

theorem Linear.jet_right (d : Linear f a) :
    jet a 1 1/leadUnit a 1 1 = 8-(ratio a)⁻¹ := by
  have ha : a ≠ 0 := by simpa using d.left
  have hb : 1+a ≠ 0 := by simpa using d.right
  have he : ratio a = (1+a)/a := by unfold ratio; field_simp; ring
  rw [he,inv_div]
  simp only [leadUnit,jet]
  field_simp
  ring

theorem Linear.scale (d : Linear f a) (hv : v ≠ 0) (hw : w ≠ 0) :
    leadUnit a 1 1/w^4 = -ratio a*((v/w)^2)^2*(leadUnit a 0 (-1)/v^4) := by
  rw [d.lead_ratio]
  field_simp

variable [CharZero K] [IsAlgClosed K]

theorem Pair.input (h : Pair P Q f J) (d : Linear f a)
    (ht : (∃ W, Poly P Q 45 W ∧ W.coeff 6 = 0) ∨ Regular P Q f J) :
    ∃ X Y u : K, Input (ratio a) X Y u := by
  obtain ⟨A,B,g⟩ := h.clear
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  obtain ⟨v,σ,s⟩ := g.site h d e₀
  obtain ⟨w,τ,t⟩ := g.site h d e₁
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C] at s
  change Site _ _ _ _ (leadUnit a 0 (-1)) v J σ at s
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C] at t
  change Site _ _ _ _ (leadUnit a 1 1) w J τ at t
  refine ⟨_,_,_,Angle.root s.leading,Angle.root t.leading,
    same_source s.head d.ratio_ne t.nz d.lead_ratio s.source_eq t.source_eq,?_⟩
  rcases ht with ⟨W,hW,he⟩|hr
  · left
    have ha := (g.local_bounds h e₀).2
    have hb := (g.local_bounds h e₁).2
    rw [g.pole h hW,← at_first (k := 40) (i := 6) (j := 4) hb 1 (by decide),
      ← at_first (k := 40) (i := 6) (j := 4) ha (-1) (by decide),
      s.six_eq,t.six_eq,total_pole s.nz t.nz d.lead_ratio] at he
    exact (mul_eq_zero.mp he).resolve_left (div_ne_zero (pow_ne_zero _ s.head) (pow_ne_zero _ s.nz))
  right
  obtain ⟨c,hc⟩ := h.common
  have hc' := relative s.head t.nz d.lead_ratio (s.shared d h e₀ hc) (t.shared d h e₁ hc)
  refine compare_cubic (div_ne_zero s.head (pow_ne_zero _ s.nz)) (d.scale s.nz t.nz)
    d.ratio_ne ?_ ?_ hc'
  · have hs := s.second d h e₀
    rw [(Cleared.interpolate g hr).1,s.amp_eq,t.amp_eq,d.jet_left] at hs
    exact hs
  have hs := t.second d h e₁
  rw [(Cleared.interpolate g hr).2,s.amp_eq,t.amp_eq,d.jet_right] at hs
  exact hs

end J2.SevenPair

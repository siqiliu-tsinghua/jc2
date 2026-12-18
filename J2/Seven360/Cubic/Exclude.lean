module

public import J2.Seven360.Cubic.Affine
public import J2.Seven360.Cubic.Variation
public import J2.SevenPair.Place
public import J2.SevenPair.Transfer

/-! # Contradiction at the prime above 71 -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


open SevenPair TwoTwentyEight Moment

variable {D₀ E₀ A₀ B₀ : Plane K}

open SevenPair.Angle Good IsLocalRing

theorem octic_zero (d : Linear f a)
    (h : Twins P Q f J 15) : octic a⁻¹ = 0 := by
  have ha : a ≠ 0 := by simpa using d.left
  obtain ⟨T,hd,he⟩ := d.reduce h.toFace (by decide) h.simple
  have ht : T.natDegree = 7 := by omega
  apply operator_octic (T := C a*T) _ (by rw [natDegree_C_mul ha,ht])
  have hi : C a*C a⁻¹ = (1 : Polynomial K) := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  norm_num [derivative_add,derivative_X,derivative_C] at he
  rw [operator_eq,derivative_C_mul]
  linear_combination he + (11*derivative (span K)*X*T-span K*T-3*span K*X*derivative T)*hi

theorem specialize (d : Linear f a)
    (h : Twins P Q f J 15) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 71 ∧ Red A (1+a⁻¹) 8 := by
  obtain ⟨A,ha,hr⟩ := SevenPair.place (p := 71) (r := 7) (by decide) (by decide) (by decide +kernel)
    (octic_zero d h)
  exact ⟨A,ha,by norm_num at hr; convert (Red.one A).add hr using 1; norm_num⟩

theorem Twins.input (h : Twins P Q f J 15) (d : Linear f a)
    (ht : Low P Q 15 3) :
    ∃ X Y u : K, SevenPair.Input (ratio a) X Y u := by
  obtain ⟨A,B,g⟩ := h.clear (by decide)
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
  right
  obtain ⟨c,hc⟩ := h.common
  have hc' := relative s.head t.nz d.lead_ratio (shared s d h e₀ hc) (shared t d h e₁ hc)
  refine compare_cubic (div_ne_zero s.head (pow_ne_zero _ s.nz)) (d.scale s.nz t.nz)
    d.ratio_ne ?_ ?_ hc'
  · have hs := second s d h e₀
    rw [(g.interpolate h (by decide) ht).1,s.amp_eq,t.amp_eq,d.jet_left] at hs
    exact hs
  have hs := second t d h e₁
  rw [(g.interpolate h (by decide) ht).2,s.amp_eq,t.amp_eq,d.jet_right] at hs
  exact hs

theorem Twins.impossible (h : Twins P Q f J 15) (ht : Low P Q 15 3) : False := by
  obtain ⟨a,d⟩ := linear_factor h.toFace h.leftRoot h.rightRoot
  obtain ⟨A,hA,hr⟩ := specialize d h
  obtain ⟨_,_,_,g⟩ := h.input d ht
  exact SevenPair.Reduction.exclude hr g

end Cubic

end J2.Seven360

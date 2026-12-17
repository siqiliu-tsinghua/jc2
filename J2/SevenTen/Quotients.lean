module

public import J2.Moment.ModelCharts
public import J2.Poles.ResidueCap
public import J2.Residue.RationalSharp
public import J2.Approx.Reverse
public import J2.Poles.FourCases
public import J2.Poles.PrincipalBound

/-! # Two finite rational powers at the seven-step terminal face -/

@[expose] public section
noncomputable section
namespace J2.SevenTen
open Polynomial Residue Poles Moment

variable {K : Type*} [Field K] {P Q R A B U V Z : Plane K}
    {f g M W : K[X]} {J a b z w : K} {m n k j i γ : ℕ}

structure Frame (P Q R : Plane K) (f : K[X]) (J : K) (γ : ℕ) : Prop
    extends Poles.Data 5 7 3 2 12 γ P Q R f J where
  origin : f.rootMultiplicity 0 = 10
  simple : ∀ t, t ≠ 0 → f.rootMultiplicity t ≤ 1

/-- In the first two relevant rows the rational powers Q³/P⁴ and Q/P
have a pole of order at most eight, confined to the tenfold root. -/
structure Rows (P Q A B : Plane K) : Prop where
  first : Box A 5 19
  second : Box B 8 32
  wa : Bound (inward 2 7) A (-34)
  wb : Bound (inward 2 7) B (-56)
  divA : x K^6 ∣ y K^7*Q^3-P^4*A
  divB : x K^9 ∣ y K^8*Q-P*B

/-- The vertical degree bounds suffice here even if the leading
coefficients have nonconstant factors outside the crossing. -/
structure AtTen (P Q : Plane K) (f : K[X]) (J : K) : Prop
    extends Poles.Face 5 7 3 2 12 P Q f J where
  origin : f.rootMultiplicity 0 = 10
  simple : ∀ t, t ≠ 0 → f.rootMultiplicity t ≤ 1
  hp : Bound (axis 1) P 60
  hq : Bound (axis 1) Q 84

theorem Frame.atTen (h : Frame P Q R f J γ) (hγ : 0 < γ) : AtTen P Q f J :=
  ⟨h.toFace,h.origin,h.simple,h.table.monic.bound,
    h.table.second.axis_of_level (by exact_mod_cast hγ)⟩

namespace AtTen

variable [CharZero K] [IsAlgClosed K] (h : AtTen P Q f J)
include h

theorem tie : Tie P Q 5 7 10 2 7 := by
  have hc := h.toFace.at_zero h.origin (by decide)
  obtain ⟨_,_,path,_,t⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 2 7) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  exact t

theorem first_quiet (t : Model (P^4) U W 240 1200) :
    Moment.Quiet U (along W*(y K^7*Q^3)) 240 6 := by
  have hs : RationalSource (P^4) (y K^7*Q^3) 60 63 2 :=
    ((h.source.power 3).denominator (by decide : 0 < 4)).multiply _
  apply t.rational_charts (r := 434) (by decide) (by decide) (by decide : 0 < 2)
    (by decide : 0 < 7) hs
  intro z k hk hz
  rw [map_pow,h.first,← pow_mul,order_pow h.monic.ne_zero] at hz
  by_cases he : z = 0
  · subst z
    rw [h.origin] at hz
    subst k
    simp only [center,map_zero,add_zero,subst_id]
    left
    exact ⟨(h.tie.first.pow 4).mono (by decide),
      (((bound_y _ _).pow _).mul (h.tie.second.pow _)).mono (by decide),fun i hi => by norm_num; omega⟩
  have hl := h.simple z he
  rw [show k = 20 by omega]
  exact .inr ⟨by decide,fun i hi => by omega⟩

theorem second_quiet (t : Model P U W 60 1200) :
    Moment.Quiet U (along W*(y K^8*Q)) 60 9 := by
  apply t.charts (r := 156) (by decide) (by decide) (by decide : 0 < 2)
    (by decide : 0 < 7) (h.source.multiple _)
  intro z k hk hz
  rw [h.first,order_pow h.monic.ne_zero] at hz
  by_cases he : z = 0
  · subst z
    rw [h.origin] at hz
    subst k
    simp only [center,map_zero,add_zero,subst_id]
    left
    exact ⟨h.tie.first,(((bound_y _ _).pow _).mul h.tie.second).mono (by decide),fun i hi => by norm_num; omega⟩
  have hl := h.simple z he
  rw [show k = 5 by omega]
  exact .inr ⟨by decide,fun i hi => by omega⟩

omit [CharZero K] [IsAlgClosed K] in
theorem pmonic : (border P).Monic := by rw [h.first]; exact h.toFace.monic.pow _

omit [CharZero K] [IsAlgClosed K] in
theorem unit : (slice P 60).eval 0 = 1 := by
  rw [slice_border,← show (border P).natDegree = 60 by
    rw [h.first,natDegree_pow,h.degree],coeff_natDegree,h.pmonic.leadingCoeff]

omit [CharZero K] [IsAlgClosed K] in
theorem unit_pow : (slice (P^4) 240).eval 0 = 1 := by
  rw [slice_border,map_pow,← show ((border P)^4).natDegree = 240 by
    rw [h.first,natDegree_pow,natDegree_pow,h.degree],coeff_natDegree,(h.pmonic.pow _).leadingCoeff]

theorem rows : ∃ A B, Rows P Q A B ∧ ∀ i v, i < 9 →
    AtIndex P Q 60 1200 i v → entry B i 7 = v := by
  have hq := h.hq
  have hp' : (border P).rootMultiplicity 0 = 50 := by
    rw [h.first,order_pow h.monic.ne_zero,h.origin]
  have hp₄ : (border (P^4)).rootMultiplicity 0 = 200 := by
    rw [map_pow,order_pow h.pmonic.ne_zero,hp']
  have hp : Bound (axis 1) (P^4) 240 := h.hp.pow 4
  obtain ⟨U,u,t⟩ := model hp h.unit_pow 1200
  obtain ⟨V,v,s⟩ := model h.hp h.unit 1200
  have h₁ : Bound (inward 2 7) (y K^7*Q^3) (-434) :=
    (((bound_y _ _).pow _).mul (h.tie.second.pow _)).mono (by decide)
  have h₂ : Bound (inward 2 7) (y K^8*Q) (-156) :=
    (((bound_y _ _).pow _).mul h.tie.second).mono (by decide)
  obtain ⟨A,hAy,hAx,hA⟩ := t.clear (by decide) (by decide : 6 ≤ 1200)
    ((bound_y_pow _ _).mul (hq.pow 3)) (h.first_quiet t)
  obtain ⟨B,hBy,hBx,hB⟩ := s.clear (by decide) (by decide : 9 ≤ 1200)
    ((bound_y_pow _ _).mul hq) (h.second_quiet s)
  have ha := Moment.bound (h.tie.first.pow 4) h₁ (k := 200)
    (by rw [wt_inward,idx_left,idx_right]; decide) (by
      rw [row_order_zero] at hp₄
      rw [← hp₄]; exact coeff_natTrailingDegree_ne_zero.mpr (by rw [map_pow]; exact (h.pmonic.pow 4).ne_zero)) hAx hA
  have hb := Moment.bound h.tie.first h₂ (k := 50)
    (by rw [wt_inward,idx_left,idx_right]; decide) (by
      rw [row_order_zero] at hp'
      rw [← hp']; exact coeff_natTrailingDegree_ne_zero.mpr h.pmonic.ne_zero) hBx hB
  refine ⟨A,B,⟨⟨hAx,hAy⟩,⟨hBx,hBy⟩,ha,hb,hA,hB⟩,?_⟩
  intro i v hi hv
  exact (s.prepared (by decide)).compare (k := 7) (by decide) (by decide)
    (h.second_quiet s) hB hi hv

end AtTen

theorem Frame.rows [CharZero K] [IsAlgClosed K] (h : Frame P Q R f J γ) (hγ : 0 < γ) :
    ∃ A B, Rows P Q A B ∧ entry B 6 7 = entry R 6 59 := by
  obtain ⟨A,B,s,read⟩ := (h.atTen hγ).rows
  obtain ⟨U,V,hv,_,he⟩ := h.table.poly.jet (by decide) (by decide : 0 < 1200)
  refine ⟨_,_,s,read _ _ (by decide) ⟨U,V,hv,?_⟩⟩
  rw [← slice_coeff R]
  exact he _ (by decide)

end J2.SevenTen

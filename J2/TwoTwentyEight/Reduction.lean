module

public import J2.TwoTwentyEight.Scale
public import J2.Good.Polynomial

/-! # Good reduction of the endpoint derivatives and variance conditions -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Good IsLocalRing

variable {K : Type*} [Field K] {M U V D E : Polynomial K} {z ε k d u v w t r x y p q a b L R : K}
variable {A : ValuationSubring K} {M' U' V' D' E' : Polynomial (ResidueField A)}
    {z' ε' d' u' v' w' t' r' x' y' p' q' a' b' L' R' : ResidueField A}

theorem redSpan (A : ValuationSubring K) : RedPoly A (span K) (span (ResidueField A)) :=
  (RedPoly.var A).mul ((RedPoly.var A).sub (RedPoly.one A))

theorem redOp (hm : RedPoly A M M') (hu : RedPoly A U U') (i j l : ℕ) :
    RedPoly A (GD.twoFactor i j l (span K) M U)
      (GD.twoFactor i j l (span (ResidueField A)) M' U') := by
  have hs := redSpan A
  exact (((((RedPoly.nat A i).mul hs).mul hm).mul hu.deriv).sub
    ((((RedPoly.nat A j).mul hs.deriv).mul hm).mul hu)).sub
      ((((RedPoly.nat A l).mul hs).mul hm.deriv).mul hu)

theorem Point.reduce (h : Point M D E z ε d p q u w) (hm : RedPoly A M M')
    (hD : RedPoly A D D') (hE : RedPoly A E E')
    (hz : Red A z z') (he : Red A ε ε') (hd : Red A d d')
    (hp : Red A p p') (hq : Red A q q')
    (hn : M'.eval z' ≠ 0) (h₁₃ : (13:ResidueField A) ≠ 0)
    (h₁₄ : (14:ResidueField A) ≠ 0) :
    ∃ u' w', Red A u u' ∧ Red A w w' ∧ Point M' D' E' z' ε' d' p' q' u' w' := by
  have m := hm.eval hz
  have m₁ := hm.deriv.eval hz
  have l := hD.eval hz
  have g := hE.eval hz
  have hw := ((Red.ofNat A 2).mul ((((Red.ofNat A 7).mul he).mul m).add m₁)).divide
    ((Red.ofNat A 13).mul m) (mul_ne_zero h₁₃ hn) w h.speed
  have ht := ((((Red.ofNat A 12).mul he).mul m).sub (((Red.ofNat A 11).mul hw).mul m)).add m₁
  have hu := ((ht.mul l).add (m.mul (hD.deriv.eval hz))).divide
    ((Red.ofNat A 14).mul (m.pow 2)) (mul_ne_zero h₁₄ (pow_ne_zero _ hn)) u h.tangent
  refine ⟨_,_,hu,hw,l.eq ((m.mul hd).mul hp) h.first,
    g.eq (((m.pow 2).mul (hd.pow 2)).mul hq) h.second,?_,?_,?_⟩
  · exact (((Red.ofNat A 13).mul m).mul hw).eq
      ((Red.ofNat A 2).mul ((((Red.ofNat A 7).mul he).mul m).add m₁)) h.speed
  · exact (((Red.ofNat A 14).mul (m.pow 2)).mul hu).eq
      ((ht.mul l).add (m.mul (hD.deriv.eval hz))) h.tangent
  exact (hE.deriv.eval hz).eq (((((Red.ofNat A 9).mul hw).sub
    ((Red.ofNat A 10).mul he)).mul g).add ((((Red.ofNat A 12).mul hu).mul m).mul l)) h.next

theorem Constraints.reduce (h : Constraints M D E L R) (hm : RedPoly A M M')
    (hD : RedPoly A D D') (hE : RedPoly A E E') (hl : Red A L L') (hr : Red A R R') :
    Constraints M' D' E' L' R' := by
  have hv := ((RedPoly.ofNat A 16).mul hE).sub ((RedPoly.ofNat A 7).mul (hD.pow 2))
  cases h with
  | full h₁ h₂ => exact .full ((hl.add hr).of_eq_zero h₁) (hv.degree h₂)
  | line h₁ h₂ hd h₃ =>
    refine .line (hl.of_eq_zero h₁) (hr.of_eq_zero h₂) ?_ (hv.degree h₃)
    rcases hd with h|h
    · exact .inl ((hD.coeff 6).of_eq_zero h)
    exact .inr (((hD.coeff 5).add (((Red.ofNat A 2).sub (hm.coeff 1)).mul
      (hD.coeff 6))).of_eq_zero h)
  | short h₁ h₂ h₃ h₄ =>
    exact .short (hl.of_eq_zero h₁) (hr.of_eq_zero h₂) (hD.degree h₃) (hv.degree h₄)
  | pair h₁ h₂ h₃ =>
    refine .pair (hD.degree h₁) ?_ ((((RedPoly.ofNat A 32).mul hE).sub
      ((RedPoly.ofNat A 15).mul (hD.pow 2))).degree h₃)
    exact (((Red.ofNat A 16).mul (hD.coeff 3)).add (((Red.ofNat A 18).sub
      ((Red.ofNat A 14).mul (hm.coeff 1))).mul (hD.coeff 4))).of_eq_zero h₂

theorem redSlope (hm : Red A z z') (hx : Red A x x') (he : Red A ε ε')
    (hd : Red A d d') (hu : Red A u u') (hw : Red A w w') :
    Red A (momentSlope z x ε d u w) (momentSlope z' x' ε' d' u' w') :=
  (hm.mul hx).mul (((((Red.ofNat A 6).mul he).sub ((Red.ofNat A 7).mul hw)).mul hd).sub
    ((Red.ofNat A 2).mul hu))

theorem redReflect (hm : RedPoly A M M') (n : ℕ) :
    RedPoly A (reflect n M) (reflect n M') := by
  obtain ⟨T,rfl,rfl⟩ := hm
  exact ⟨reflect n T,by ext i; rw [coeff_map,coeff_reflect,coeff_reflect,coeff_map],
    by ext i; rw [coeff_map,coeff_reflect,coeff_reflect,coeff_map]⟩

theorem reduce_conditions {moving : Bool} (h : Conditions moving M D E L R)
    (hm : RedPoly A M M') (hD : RedPoly A D D') (hE : RedPoly A E E')
    (hl : Red A L L') (hr : Red A R R') : Conditions moving M' D' E' L' R' := by
  cases moving
  · exact Constraints.reduce h hm hD hE hl hr
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hv := ((RedPoly.ofNat A 16).mul hE).sub ((RedPoly.ofNat A 7).mul (hD.pow 2))
  have hx := (RedPoly.one A).sub (redReflect (((redSpan A).pow 2).mul hm) 6)
  have hy := ((((RedPoly.one A).add ((RedPoly.ofNat A 3).mul hx)).add
    ((RedPoly.ofNat A 6).mul (hx.pow 2))).add ((RedPoly.ofNat A 10).mul (hx.pow 3))).add
      ((RedPoly.ofNat A 15).mul (hx.pow 4))
  exact ⟨(hl.add hr).of_eq_zero h₁,hv.degree h₂,
    ((((redReflect hD 7).pow 3).mul hy).coeff 4).of_eq_zero h₃⟩

theorem Input.reduce {moving : Bool} (h : Input M x p q y a b r d u v w t U V D E moving)
    (monic : M.Monic) (hm : RedPoly A M M') (hU : RedPoly A U U') (hV : RedPoly A V V')
    (hx : Red A x x') (hp : Red A p p') (hq : Red A q q')
    (hy : Red A y y') (ha : Red A a a') (hb : Red A b b')
    (hr : Red A r r') (hd : Red A d d')
    (h₀ : M'.eval 0 ≠ 0) (h₁ : M'.eval 1 ≠ 0)
    (h₁₃ : (13:ResidueField A) ≠ 0) (h₁₄ : (14:ResidueField A) ≠ 0)
    (h₁₆ : (16:ResidueField A) ≠ 0) :
    ∃ u' v' w' t' D' E', Input M' x' p' q' y' a' b' r' d' u' v' w' t' U' V' D' E' moving := by
  have hD : RedPoly A D (firstOp M' U') := by rw [← h.first]; exact redOp hm hU 2 9 1
  have hs := redOp hm hV 4 19 5
  obtain ⟨E',hE⟩ : ∃ E', RedPoly A E E' := by
    have he := ((Red.ofNat A 16).inv h₁₆).const.mul
      (((RedPoly.ofNat A 9).mul (hD.pow 2)).sub hs)
    have hn := (Red.ofNat A 16).ne h₁₆
    have hm' : C ((16:K)⁻¹)*(9*D^2-secondOp M V) = E := by
      rw [h.second,sub_sub_cancel,← mul_assoc,← map_ofNat C (n := 16),← map_mul,inv_mul_cancel₀ hn,
        map_one,one_mul]
    exact ⟨_,hm' ▸ he⟩
  obtain ⟨u',w',hu,hw,hl⟩ := h.left.reduce hm hD hE (Red.zero A) (Red.one A).neg hd hp hq h₀ h₁₃ h₁₄
  obtain ⟨v',t',hv,ht,hi⟩ := h.right.reduce hm hD hE (Red.one A) (Red.one A)
    (hr.mul hd) ha hb h₁ h₁₃ h₁₄
  refine ⟨u',v',w',t',_,E',hU.degree h.ud,hV.degree h.vd,hD.degree h.dd,hE.degree h.ed,rfl,
    hs.eq (((RedPoly.ofNat A 9).mul (hD.pow 2)).sub ((RedPoly.ofNat A 16).mul hE)) h.second,
    hm.dvd ((((redSpan A).mul hm.deriv).mul hV).add (hD.pow 2)) monic h.remainder,
    hl,hi,reduce_conditions h.cases hm hD hE ?_ ?_⟩
  all_goals
    have h₀' := hm.eval (Red.zero A)
    have h₁' := hm.eval (Red.one A)
    have hgap := (Red.ofNat A 2).mul (((hr.pow 4).mul
      ((h₁'.mul hy).mul (hr.mul hd))).sub ((h₀'.mul hx).mul hd))
  · exact hgap.sub (redSlope h₀' hx (Red.one A).neg hd hu hw)
  exact hgap.sub ((hr.pow 4).mul (redSlope h₁' hy (Red.one A) (hr.mul hd) hv ht))

end J2.TwoTwentyEight

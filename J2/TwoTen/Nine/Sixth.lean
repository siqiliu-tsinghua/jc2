module

public import J2.TwoTen.Nine.Expansion

/-! # A polynomial certificate for the sixth square-root coefficient

Write X L = t S + V. The failure of the second residue gives deg V ≤ 5.
Two comparisons leave different leading coefficients for the same square.
-/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Nine
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] {A B T S L R D Z V W t U : Polynomial K}

theorem small_difference (hs : S.natDegree = 9) (hl : Cap L 8) (hr : Cap R 7)
    (ht : Cap t 0) (hu : Cap U 15) (he : X^2*(S*L+R)-U = (S^2+2*L)*(t*X)) :
    Cap (X*L-t*S) 5 := by
  have hx : Cap (X:Polynomial K) 1 := natDegree_X.le
  have hh : Cap (X*S*(X*L-t*S)) 15 := by
    rw [show X*S*(X*L-t*S) = U+2*(L*t*X)-X^2*R by linear_combination he]
    exact (hu.add (((hl.mul ht).mul hx).scale 2)).sub ((hx.pow 2).mul hr)
  exact hh.factor (m := 10) (by
    rw [natDegree_mul X_ne_zero (by intro h; simp [h] at hs),natDegree_X,hs]) (by decide)

theorem Expansion.truncate (h : Expansion S L R D Z 8)
    (he : X*L = t*S+V) (hv : Cap V 5) :
    ∃ W : Polynomial K, Cap W 1 ∧ 2*(X^2*R) = 3*t^2*S+6*t*V+W ∧
    X^3*D+t^3*S+3*t^2*V+t*W = 0 ∧
    X^3*Z = 2*(t*S*X^2*D)+3*(V*X^2*D)+V^3+X^3*R^2 := by
  let W := 2*X^2*R-3*t^2*S-6*t*V
  have hx : Cap (X:Polynomial K) 1 := natDegree_X.le
  have hs : Cap S 9 := h.degree.le
  have hd : Cap D 6 := h.diff
  have hr : Cap R 7 := h.rest
  have hw : S*W = X^2*D+3*V^2 := by
    rw [h.eqn]
    unfold W
    linear_combination 3*(X*L+t*S+V)*he
  have hw' : Cap W 1 := by
    have h₁ : Cap (S*W) 10 := by
      rw [hw]
      exact ((hx.pow 2).mul hd).add ((hv.pow 2).scale 3)
    exact h₁.factor h.degree (by decide)
  have hh : S^2*(X^3*D+t^3*S+3*t^2*V+t*W) =
      X^3*Z-2*(t*S*X^2*D)-3*(V*X^2*D)-V^3-X^3*R^2 := by
    rw [h.identity]
    linear_combination t*S*hw - (3*X^2*D+(X*L)^2+(X*L)*(t*S+V)+(t*S+V)^2)*he
  have hc : X^3*D+t^3*S+3*t^2*V+t*W = 0 := by
    have ht : Cap t 0 := by
      have hh : Cap (S*t) 9 := by
        rw [mul_comm,show t*S = X*L-V by linear_combination -he]
        exact (hx.mul h.low).sub hv
      exact hh.factor h.degree (by decide)
    have h₁ : Cap (S^2*(X^3*D+t^3*S+3*t^2*V+t*W)) 17 := by
      rw [hh]
      exact (((((hx.pow 3).mul h.bound).sub ((((ht.mul hs).mul (hx.pow 2)).mul hd).scale 2)).sub
        (((hv.mul (hx.pow 2)).mul hd).scale 3)).sub (hv.pow 3)).sub ((hx.pow 3).mul (hr.pow 2))
    exact h₁.zero_factor (m := 18) (by rw [natDegree_pow,h.degree]) (by decide)
  refine ⟨W,hw',by unfold W; ring,hc,?_⟩
  linear_combination S^2*hc-hh

theorem Expansion.contradiction (h : Expansion S L R D Z 8)
    (ht : Cap t 0) (hn : t ≠ 0) (hv : Cap (X*L-t*S) 5) : False := by
  let V := X*L-t*S
  obtain ⟨W,hw,hr,hc,hz⟩ := h.truncate (t := t) (V := V) (by unfold V; ring) hv
  let G := 6*t*V+W
  let I := 3*t^2*V+t*W
  have hx : Cap (X:Polynomial K) 1 := natDegree_X.le
  have hs : Cap S 9 := h.degree.le
  have hd : Cap D 6 := h.diff
  have hg : Cap G 5 := by
    unfold G
    rw [mul_assoc]
    exact ((ht.mul hv).scale 6).add hw
  have hi : Cap I 5 := by
    unfold I
    rw [mul_assoc]
    exact (((ht.pow 2).mul hv).scale 3).add (ht.mul hw)
  have he : t^4*S^2 = 4*(X^4*Z)+8*(t*S*I)-12*(V*X^3*D)-4*(X*V^3)-
      6*(t^2*S*G)-G^2 := by
    unfold I G
    linear_combination -4*X*hz-8*t*S*hc-(2*X^2*R+3*t^2*S+(6*t*V+W))*hr
  have hh : Cap (t^4*S^2) 16 := by
    rw [he]
    exact (((((((hx.pow 4).mul h.bound).scale 4).add (((ht.mul hs).mul hi).scale 8)).sub
      (((hv.mul (hx.pow 3)).mul hd).scale 12)).sub ((hx.mul (hv.pow 3)).scale 4)).sub
      ((((ht.pow 2).mul hs).mul hg).scale 6)).sub (hg.pow 2)
  rw [mul_comm] at hh
  exact pow_ne_zero 4 hn (hh.zero_factor (m := 18) (by rw [natDegree_pow,h.degree]) (by decide))

variable [CharZero K] {u J : K}

/-- The two quotients may be computed independently by different residue
decompositions. Only the angle polynomials need to agree. -/
theorem sixth (h : EndForm 2 3 9 2 A B u J) (hn : J ≠ 0)
    (ht : T.degree < 18) (hh : A ∣ B-T)
    (hu : U.degree < 18) (hu' : A ∣ X^2*B-U) : U.coeff 17 ≠ 0 := by
  intro h₀
  have hd := le_natDegree_of_ne_zero (fifth h hn ht hh)
  obtain ⟨S,he⟩ := hh
  obtain ⟨hs,hT,_⟩ := quotient h ht he
  obtain ⟨t,hn',hv,hv'⟩ := second_division h ht he (le_antisymm hT hd) hu h₀ hu'
  have he' : B = A*S+T := sub_eq_iff_eq_add.mp he
  obtain ⟨L,R,D,h₁,h₂,sys⟩ := expansion (k := 8) h.da hs hT (by decide) (by decide)
    (drop h hn).2 (by rw [he'])
  rw [h₁,h₂] at hv
  have hc : Cap (C t) 0 := by simp [Cap]
  exact sys.contradiction hc (C_ne_zero.mpr hn') (small_difference hs sys.low sys.rest hc hv' hv)

end J2.TwoTen.Nine

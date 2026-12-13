module

public import J2.Transfer.Sector

/-! # Propagating through the sector by strict changes of face -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P V : Plane K} {ω w v : Weight}
  {A B T a b d e x y : ℤ}

theorem Anchor.commute (h : Anchor ω P A) (hj : Tracks ω P A (jac P V) B)
    (hb : Top ω (jac P V) B) (hg : B ≤ A+T-ω 0-ω 1)
    (hw : Beyond ω w) (hp : Top w P a) (hv : Top w V b) (he : A*b = T*a) :
    jac (face w a P) (face w b V) = 0 := by
  obtain ⟨l,hl⟩ := top_exists w hb.nonzero
  have he' := (hj hw hp hl).1
  have hh : l < a+b-w 0-w 1 := by
    apply lt_of_mul_lt_mul_left _ h.pos.le
    linear_combination he' - he + h.strict hw hp.bound +
      mul_le_mul_of_nonneg_right hg (h.positive hw hp.bound).le
  rw [← hp.bound.face_jac hv.bound]
  exact hl.bound.face_zero hh

variable [CharZero K]

theorem Anchor.rotate (h : Anchor ω P A) (hj : Tracks ω P A (jac P V) B)
    (hb : Top ω (jac P V) B) (hg : B ≤ A+T-ω 0-ω 1)
    (hP : Top v P x) (hV : Top v V y)
    (path : ∀ u t, 0 < u → 0 < t → Beyond ω (blend w v u t))
    (hp : Top w P a) (hq : Top w V b)
    (hf : Top v (face w a P) d) (hk : Top v (face w b V) e)
    (he : A*b = T*a) (he' : A*e = T*d) : A*y = T*x := by
  induction hn : (x+y-(d+e)).toNat using Nat.strong_induction_on generalizing w a b d e with
  | h n ih =>
    have h₁ := hP.subface_le hf
    have h₂ := hV.subface_le hk
    by_cases hh : x+y ≤ d+e
    · rw [show x = d by omega,show y = e by omega]
      exact he'
    have hbound : ¬Bound v (P*V) (d+e) := fun hz => hh ((hP.mul hV).le hz)
    obtain ⟨u,t,hu,ht,hb',m,hm,hm'⟩ :=
      (hp.mul hq).bound.next (hp.refine_mul hq hf hk).bound hbound
    obtain ⟨hp',hq'⟩ := hp.upper_next hq hf hk hb'
    obtain ⟨d',hf'⟩ := top_exists v hp'.ne
    obtain ⟨e',hk'⟩ := top_exists v hq'.ne
    have hle := (hp'.refine_mul hq' hf' hk').bound
    rw [show u*a+t*d+(u*b+t*e) = u*(a+b)+t*(d+e) by ring] at hle
    have hlt := hm'.trans_le (hle m hm)
    have hw' := path u t hu ht
    have path' : ∀ i j, 0 < i → 0 < j → Beyond ω (blend (blend w v u t) v i j) := by
      intro i j hi hj
      rw [show blend (blend w v u t) v i j = blend w v (i*u) (i*t+j) by
        funext l; simp only [blend]; ring]
      exact path _ _ (mul_pos hi hu) (add_pos (mul_pos hi ht) hj)
    have heq : A*(u*b+t*e) = T*(u*a+t*d) := by linear_combination u*he + t*he'
    have hh' := h.commute hj hb hg hw' hp' hq' heq
    have hr := commuting_extrema hp' hq' (h.positive hw' hp'.bound) hh' heq hf' hk'
    exact ih (x+y-(d'+e')).toNat (by omega) path' hp' hq' hf' hk' heq hr rfl

theorem Anchor.propagate (h : Anchor ω P A) (hj : Tracks ω P A (jac P V) B)
    (hb : Top ω (jac P V) B) (ht : Top ω V T)
    (hs : ∀ {v d e}, After ω v → Top v (face ω A P) d → Top v (face ω T V) e → A*e = T*d) :
    Tracks ω P A V T := by
  have hg := hb.le (h.top.bound.jac ht.bound)
  have first {v x y} (hv : After ω v) (hp : Top v P x) (hq : Top v V y) :
      A*y = T*x := by
    obtain ⟨d,hf⟩ := top_exists v h.top.ne
    obtain ⟨e,hk⟩ := top_exists v ht.ne
    exact h.rotate hj hb hg hp hq (w := ω)
      (fun _ _ hu ht => .inl (hv.mix (by rw [mul_comm,sub_self]) hu ht))
      h.top ht hf hk (mul_comm _ _) (hs hv hf hk)
  intro v x y hv hp hq
  suffices hr : A*y = T*x from ⟨hr,h.commute hj hb hg hv hp hq hr⟩
  rcases hv with hv|hv
  · exact first hv hp hq
  let z := dir 1 (-1)
  have hz : After ω z := ⟨by simp [z,add_comm,h.sum]⟩
  obtain ⟨a,ha⟩ := top_exists z hp.nonzero
  obtain ⟨b,hb'⟩ := top_exists z hq.nonzero
  obtain ⟨d,hf⟩ := top_exists v ha.ne
  obtain ⟨e,hk⟩ := top_exists v hb'.ne
  have he := first hz ha hb'
  have hj' := h.commute hj hb hg (.inl hz) ha hb' he
  have he' := commuting_extrema ha hb' (h.positive (.inl hz) ha.bound) hj' he hf hk
  apply h.rotate hj hb hg hp hq _ ha hb' hf hk he he'
  intro u t hu ht'
  right
  simp only [blend,z,dir_zero,dir_one,mul_one,mul_neg]
  exact ⟨add_pos hu (mul_pos ht' hv.1),by
    linear_combination mul_nonpos_of_nonneg_of_nonpos ht'.le hv.2⟩

theorem Anchor.track_gap (h : Anchor ω P A) (hj : Tracks ω P A (jac P V) B)
    (hb : Top ω (jac P V) B) (ht : Top ω V T) (hgap : B < A+T-ω 0-ω 1) :
    Tracks ω P A V T := by
  apply h.propagate hj hb ht
  intro v d e _ hf hk
  have hc : jac (face ω A P) (face ω T V) = 0 := by
    rw [← h.top.bound.face_jac ht.bound]
    exact hb.bound.face_zero hgap
  exact commuting_extrema h.top ht h.pos hc (mul_comm _ _) hf hk

end J2

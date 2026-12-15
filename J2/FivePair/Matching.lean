module

public import J2.FivePair.Compare
public import J2.FivePair.Clock
public import J2.FivePair.Gaps

/-! # Matching the squared amplitudes without choosing a representative of an angle -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD

variable {K : Type*} [Field K] {A H L f g S : K[X]} {a b c r t v w : K}


open Check

/-- The leading and second-power amplitudes at one terminal point. -/
def Signature (u J k m : K) : Prop :=
  u ≠ 0 ∧ ∃ t c v : K, t ≠ 0 ∧ k = u*t^2/4 ∧ m = u^2*c*t^3/2 ∧
    128*J = 20*u^9*t^11*v ∧ Horner.val (v^2) Exact.angle = 0 ∧
    (Exact.mixedScale:K)*(c*v)+Horner.val (v^2) Exact.mixed = 0

variable [CharZero K] {u J k m l n : K}

theorem signature (h : TwoEighty.Five A H f g u J) (hp : Normalized f a c v w t) :
    Signature u J (u*t^2/4) (u^2*c*t^3/2) := by
  obtain ⟨he,hj⟩ := hp.equations h
  exact ⟨h.unit,t,c,_,hp.tn,rfl,rfl,hj,he.invariant hp.en⟩

theorem Signature.matching (h : Signature u J k m) (g : Signature (-r*u) J l n)
    (hj : J ≠ 0) (he : k+l = 0)
    (hr : r = 1 ∨ Horner.val (r^7) Exact.seventh = 0) :
    r = 1 ∧ m+n = 0 := by
  obtain ⟨hu,t,c,v,ht,hk,hm,ha,hv,hc⟩ := h
  obtain ⟨hw,s,d,w,hs,hl,hn,hb,hw',hd⟩ := g
  have rn : r ≠ 0 := by intro hh; exact hw (by rw [hh,neg_zero,zero_mul])
  have hv' : v ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at ha
    exact mul_ne_zero (by norm_num) hj ha
  have hs' : t^2 = r*s^2 := by
    rw [hk,hl] at he
    apply mul_left_cancel₀ hu
    linear_combination 4*he
  have h₁ : t^11*v = -r^9*s^11*w := by
    apply mul_left_cancel₀ (show (20:K)*u^9 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hu))
    linear_combination hb-ha
  have h₂ : v^2 = w^2*r^7 := by
    have hh := congrArg (· ^ 2) h₁
    rw [mul_pow,← pow_mul,show 11*2 = 2*11 from rfl,pow_mul,hs',mul_pow] at hh
    apply mul_left_cancel₀ (pow_ne_zero 11 (mul_ne_zero rn (pow_ne_zero 2 hs)))
    linear_combination hh
  have hr' : r = 1 := hr.resolve_right fun hx => Exact.compare hw' hx (h₂ ▸ hv)
  subst r
  rw [one_mul] at hs'
  rw [one_pow,mul_one] at h₂
  rw [one_pow,neg_one_mul] at h₁
  have hc' : c*v = d*w := by
    rw [h₂] at hc
    apply mul_left_cancel₀ (show (Exact.mixedScale:K) ≠ 0 from Int.cast_ne_zero.mpr Exact.scale_ne)
    linear_combination hc-hd
  have h₃ : s^3*v = -t^3*w := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    have h₄ : t^3*v = -s^3*w := by
      apply mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 2 hs))
      calc
        _ = (t^2)^4*(t^3*v) := by rw [hs']
        _ = _ := by linear_combination h₁
    rw [show t^3*(-t^3*w) = -((t^2)^3)*w by ring,hs']
    linear_combination s^3*h₄
  refine ⟨rfl,?_⟩
  rw [hm,hn]
  apply mul_left_cancel₀ hv'
  linear_combination u^2*t^3*hc'/2 + u^2*d*h₃/2

theorem Relation.symmetric (h : Relation (X*(X-C t)) H L 1)
    (hh : H.natDegree = 2) (hl : L.natDegree = 5) (hj : J ≠ 0)
    (h₀ : Signature ((-t)^5*H.eval 0) J k m)
    (h₁ : Signature (t^5*H.eval t) J l n) (he : k+l = 0) :
    m+n = 0 ∧ ∃ b : K, 5*b^3+6*b^2+20*b+120 = 0 ∧
      t*(derivative ((X-C t)^5*H)).eval 0 = -(5+b)*((-t)^5*H.eval 0) := by
  have hw := h.left_unit
  obtain ⟨g,hd,hg⟩ := h.normalize hh hl
  obtain ⟨hr,hb⟩ := hg.eliminate hd
  have hv : t^5*H.eval t = -(H.eval t/H.eval 0)*((-t)^5*H.eval 0) := by field_simp
  rw [hv] at h₁
  obtain ⟨he',hz⟩ := h₀.matching h₁ hj he hr
  refine ⟨hz,_,hb he',?_⟩
  have hp := normalized_quad hh hw t
  rw [he'] at hp
  have hv' := congrArg (fun p : K[X] => (derivative p).eval 0) hp
  norm_num [quadratic,derivative_comp,derivative_mul,derivative_pow] at hv'
  norm_num [derivative_mul,derivative_pow]
  linear_combination (-t)^5*hv'

end J2.FivePair

module

public import J2.TwoEighty.DoubleCover
public import J2.TwoEighty.Quintic

/-! # The direct fivefold root in degree 280 -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open MvPolynomial Cover Residue

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}

theorem tangent (a t u : K) (T : Plane K) :
    ∃ W, test 11 4 a t (zoom 11 4 (C u+x K*T)) (weight a t u t u) = x K^22*W ∧
      border W = Polynomial.C (4*a^3)*Polynomial.X^2 := by
  let S := zoom 11 4 T
  let A := C a+x K^11*y K+C t*x K^4+x K^8*(C u+x K^4*S)
  let B := 2*C a*(y K+x K*S)+x K^5*(C u+x K^3*y K+x K^4*S)^2
  have hc : test 11 4 a t (zoom 11 4 (C u+x K*T)) (conic a t u) = x K^11*B := by
    simp only [test,conic,zoom,B,S,map_ofNat,map_pow,map_add,map_mul,map_sub,subst_x,subst_y,subst_C]
    ring
  refine ⟨A*(B*B),?_,?_⟩
  · rw [weight,map_mul,map_mul,hc]
    have he : test 11 4 a t (zoom 11 4 (C u+x K*T)) (y K) = A := by
      simp only [test,zoom,A,S,map_add,map_mul,subst_x,subst_y,subst_C]
    rw [he]
    ring
  · simp [A,B,map_ofNat]
    ring

variable [CharZero K] [IsAlgClosed K]

theorem third (h : Branch P Q H z 56 4 5 42 14 7 2 14 5 5) : False := by
  obtain ⟨U,V,F,L,a,c,d,h⟩ := frame (p := 1) h (by decide) rfl (by decide) (by decide)
  have ha := h.orbit a rfl
  have ch := h.data.chart ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨M,N,path,h',t⟩ := ch.forced (a := 11) (b := 4)
    (by decide +kernel) (by decide) rfl
  obtain ⟨v,w,T,hh⟩ := path.carry_denominator
  have hc : Carry (center a (U^1)) (center a V) (M^1) N v (C w+x K*T) := hh 1
  rw [pow_one,pow_one] at hc
  obtain ⟨g,hg,_⟩ := order_factor h.data.monic.ne_zero a
  rw [ha] at hg
  obtain ⟨J,hJ,hjac⟩ := ch.equation
  have form := t.endForm h' path h.data.axis.first h.data.axis.second hjac
    hg (d := 1) rfl (by decide) rfl
  obtain ⟨_,_,hterm⟩ := form.compress (by norm_num [hJ])
    (by decide) (by decide) (by decide) (q := 11) rfl
  obtain ⟨W,hW,hb⟩ := tangent a v w T
  have hv := h.test v w v w
  rw [pow_one] at hv
  obtain ⟨R,hd,hr,hdiv⟩ := hc.leading hv (by decide) t.ap t.bp t.first t.second hW
    rfl (by decide) form.da
  rw [hb] at hdiv
  exact second_nonzero hterm (mul_ne_zero (by norm_num) (pow_ne_zero _ h.nonzero))
    hd (hr.trans (zero_mul _)) hdiv

end J2.TwoEighty

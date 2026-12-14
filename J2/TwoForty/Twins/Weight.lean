module

public import J2.TwoForty.Twins.Triple

/-! # The first two terms of a polynomial weight at a triple root -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Twins
open MvPolynomial Poles Twin Residue

variable {K : Type*} [Field K] {P Q U V T G W : Plane K}
    {f : Polynomial K} {z δ c t J v : K} {i d : ℕ}

/-- Local form of the quadratic weight after the first split. The error in
the linear translation is recorded by the scalar t. -/
def Adapted (G : Plane K) (z δ c t : K) : Prop :=
  ∃ A B, border A = Polynomial.C c ∧
    G = (y K-C z-C δ*x K+C t*x K)*A+x K^2*B

namespace Adapted
variable (g : Adapted G z δ c t)
include g

theorem eval (w : K) : (border G).eval w = (w-z)*c := by
  obtain ⟨A,B,ha,rfl⟩ := g
  simp [ha]

theorem second (T : Plane K) :
    ∃ W, test 3 2 z δ T G = x K^2*W ∧ border W = Polynomial.C (t*c) := by
  obtain ⟨A,B,ha,rfl⟩ := g
  refine ⟨(x K*y K+x K^2*T+C t)*test 3 2 z δ T A+x K^2*test 3 2 z δ T B,?_,?_⟩
  · simp [test]; ring
  rw [map_add,map_mul,border_test (by decide) (by decide) _ _ _ A,ha]
  simp

end Adapted

theorem Adapted.third (g : Adapted G z δ c 0) (T : Plane K) :
    ∃ W, test 3 2 z δ T G = x K^3*W ∧ border W = Polynomial.X*Polynomial.C c := by
  obtain ⟨A,B,ha,rfl⟩ := g
  refine ⟨(y K+x K*T)*test 3 2 z δ T A+x K*test 3 2 z δ T B,?_,?_⟩
  · simp [test]; ring
  rw [map_add,map_mul,border_test (by decide) (by decide) _ _ _ A,ha]
  simp

namespace Triple
variable [CharZero K] [IsAlgClosed K] (h : Triple P Q f J z δ T)
include h

theorem zero (hs : ∀ w, w ≠ z → f.rootMultiplicity w ≤ 1)
    (g : Adapted G z δ c 0) (hv : Twin.Moment P Q (G^d) i v) (hi : i < 10)
    (hd : 3*d ≤ 16) (ht : 2*i < 12+3*d) : v = 0 := by
  obtain ⟨W,he,_⟩ := g.third (zoom 3 2 T)
  exact h.silent hd (by rw [map_pow,he,mul_pow,← pow_mul]; exact dvd_mul_right _ _)
    ht v (h.focus hs hv hi)

theorem seven (hs : ∀ w, w ≠ z → f.rootMultiplicity w ≤ 1)
    (g : Adapted G z δ c t) (hc : c ≠ 0) (hv : Twin.Moment P Q G 7 0) : t = 0 := by
  obtain ⟨W,he,hb⟩ := g.second (zoom 3 2 T)
  exact (mul_eq_zero.mp (h.local_ne (h.focus hs hv (by decide)) he rfl (by decide) hb)).resolve_right hc

theorem nine (hs : ∀ w, w ≠ z → f.rootMultiplicity w ≤ 1) (g : Adapted G z δ c 0)
    (hc : c^2 = 1) (hv : Twin.Moment P Q (G^2) 9 v) :
    24696*v^7*amplitude f 3 z^8 = -(2*J)^3 := by
  obtain ⟨W,he,hb⟩ := g.third (zoom 3 2 T)
  have ht : test 3 2 z δ (zoom 3 2 T) (G^2) = x K^6*W^2 := by
    rw [map_pow,he,mul_pow,← pow_mul]
  obtain ⟨A,B,R,hf,hr,hR,hdiv⟩ := h.read_at (h.focus hs hv (by decide)) ht rfl (by decide)
  rw [map_pow,hb,mul_pow,← map_pow,hc,map_one,mul_one] at hdiv
  exact hf.quadratic_law (by norm_num [h.side.jn]) hr hR hdiv

end Triple

theorem vanish_mul {m N : ℕ} (hv : Value P Q m N i 0) (c : K) :
    Value P (C c*Q) m N i 0 := by
  obtain ⟨D,R,h,hd,hr⟩ := hv
  refine ⟨D,C c*R,?_,hd,by rw [entry_scale,hr,mul_zero]⟩
  simpa [dilate] using h.scale 1 (one_ne_zero (α := K)) one_ne_zero c

variable [CharZero K] [IsAlgClosed K]

theorem double_nonzero {w : K} (h : Side P Q f J 5 4) (hz : f.rootMultiplicity w = 2)
    (hg : (border G).eval w ≠ 0)
    (hv : Value (center w P) (center w (G*Q)) 4 128 7 0) : False := by
  have ht := vanish_mul hv ((border G).eval w)⁻¹
  let L := C ((border G).eval w)⁻¹*G
  have hv' : Value (center w P) (center w (L*Q)) 4 128 7 0 := by
    simpa [L,center,mul_assoc] using ht
  have hh := h.double_law hz (G := L)
    (by simp [L,hg]) hv'
  norm_num [h.jn] at hh

theorem Triple.no_double (h : Triple P Q f J z δ T)
    (g : Adapted G z δ c t) (hc : c ≠ 0) (hv : Twin.Moment P Q (G^2) 7 0) :
    ∀ w, w ≠ z → f.rootMultiplicity w ≤ 1 := by
  intro w hw
  by_contra! hn
  have := Cover.two_orders h.side.monic.ne_zero hw
  rw [h.root,h.side.degree] at this
  have he : f.rootMultiplicity w = 2 := by omega
  refine double_nonzero h.side he
    (G := G^2) (by rw [map_pow,Polynomial.eval_pow,g.eval]; exact pow_ne_zero _ (mul_ne_zero
      (sub_ne_zero.mpr hw) hc)) (h.side.focus he (by decide) (by decide) hv (by decide) ?_)
  intro p hp hn
  by_cases hpz : p = z
  · subst p
    obtain ⟨L,hL,_⟩ := g.second (zoom 3 2 T)
    rw [h.root]
    exact h.silent (d := 4) (by decide)
      (by rw [map_pow,hL,mul_pow,← pow_mul]; exact dvd_mul_right _ _) (by decide)
  have := three_orders h.side.monic.ne_zero hp hpz hw
  rw [h.side.degree,h.root,he] at this
  omega

omit [IsAlgClosed K] in
theorem incompatible {a b w : K} (hj : J ≠ 0)
    (ha : 196*v^7*a^3 = 3*(2*J)^2) (hb : 196*v^7*b^3 = 3*(2*(-J))^2)
    (ha' : 24696*w^7*a^8 = -(2*J)^3) (hb' : 24696*w^7*b^8 = -(2*(-J))^3) : False := by
  have hv : 196*v^7 ≠ 0 := fun h => (by norm_num [hj] : 3*(2*J)^2 ≠ 0)
    (ha.symm.trans (by rw [h,zero_mul]))
  have he : a^3 = b^3 := mul_left_cancel₀ hv (by rw [ha,hb]; ring)
  have ht := congrArg (fun t : K => t^3) ha'
  rw [mul_pow,← pow_mul,mul_comm 8,pow_mul,he,← pow_mul,mul_comm 3,pow_mul,← mul_pow,hb'] at ht
  apply pow_ne_zero 9 hj
  linear_combination ht/1024

end J2.TwoForty.Twins

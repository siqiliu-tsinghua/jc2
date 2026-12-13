module

public import J2.Twin.Front
public import J2.Residue.Multiplier
public import J2.Cover.Orbit

/-! # The two normalized factors and their local moments -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {P Q B R U V G : Plane K} {f : Polynomial K}
    {z J v : K} {d e k i m : ℕ}

structure Side (P Q : Plane K) (f : Polynomial K) (J : K) (d e : ℕ) : Prop where
  dp : 0 < d
  bound : e ≤ 5*d
  monic : f.Monic
  degree : f.natDegree = 5
  first : border P = f^2
  second : border Q = f^3
  jn : J ≠ 0
  eqn : localJac (↑(2*d:ℕ)) (↑(3*d:ℕ)) P Q = C J*x K^(5*d-e)

theorem Front.side (h : Front P Q f J) :
    Side (inner 10 P) (inner 15 Q) f J 5 4 :=
  ⟨by decide,by decide,h.monic,h.deg,h.innerP,h.innerQ,h.jn,h.innerEq⟩

def Moment (P Q G : Plane K) (i : ℕ) (v : K) : Prop :=
  ∃ B R, Piece P (G*Q) B R 10 128 ∧ entry R i 9 = v

theorem Moment.neg (h : Moment P Q G i v) : Moment P (-Q) G i (-v) := by
  obtain ⟨B,R,h,he⟩ := h
  obtain ⟨D,L,Z,T,hc,hp,hq⟩ := h.data
  refine ⟨B,-R,⟨h.monic,?_,D,-L,Z,-T,hc,hp,by rw [mul_neg,hq]; ring⟩,?_⟩
  · unfold Low; simpa using (show Bound (axis 1) R ((10:ℤ)-1) from h.low).C_mul (-1)
  · rw [← he,entry,entry,coeff_neg]

namespace Side
variable (h : Side P Q f J d e)
include h

theorem centered (z : K) :
    localJac (↑(2*d:ℕ)) (↑(3*d:ℕ)) (center z P) (center z Q) =
      C J*x K^(5*d-e) := by
  rw [center,localJac_subst_y,h.eqn]
  simp [y]

theorem source : Source P Q (2*d) (3*d) e := by
  refine ⟨J,?_⟩
  rw [← Nat.cast_add,← add_mul,← Nat.cast_sub h.bound,Int.toNat_natCast,h.eqn]

theorem chart (hz : f.rootMultiplicity z = k) (hk : d < e*k) :
    Chart (center z P) (center z Q) 2 3 d e k := by
  have hn := mt (Polynomial.comp_X_add_C_eq_zero_iff (t := z)).mp h.monic.ne_zero
  have he : (f.comp (Polynomial.X+Polynomial.C z)).rootMultiplicity 0 = k := by
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,Polynomial.comp_X,
      ← Polynomial.rootMultiplicity_eq_natTrailingDegree,hz]
  refine ⟨by decide,by decide,by decide,h.dp,hk,h.bound,Double.Column.starts ?_ hn he,
    Double.Column.starts ?_ hn he,J,h.jn,h.centered z⟩
  · rw [border_center,h.first,Polynomial.pow_comp]
  · rw [border_center,h.second,Polynomial.pow_comp]

theorem denominator (hp : Piece P G B R 10 128) : J2.border B = f^2 :=
  hp.border_of_degree (by decide) (h.monic.pow 2) (by rw [Polynomial.natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
theorem silent (hv : Moment P Q G i v) (hi : i < 128)
    (h₀ : ∀ z, 0 < f.rootMultiplicity z → Silent P (G*Q) 2 (f.rootMultiplicity z) 128 i z) :
    v = 0 := by
  obtain ⟨B,R,hh,rfl⟩ := hv
  by_contra hn
  obtain ⟨z,l,D,T,hk,_,he,_,hw,hD,ht⟩ := hh.local_pole (by decide) hi hn
  rw [h.denominator hh,order_pow h.monic.ne_zero] at he
  subst l
  exact ht (h₀ z (Nat.pos_of_mul_pos_left hk) _ ⟨_,_,hw,hD,rfl⟩)

theorem light (he : e ≤ d) (hi : (i:ℤ)*2 < 4*d) (hn : i+2*(2*d) < 128)
    (G : Plane K) (z : K) : Silent P (G*Q) 2 1 128 i z := by
  rintro v ⟨B,R,hw,hb,rfl⟩
  by_contra hv
  have hh := hw.power_weight (by decide) hb hn hv ((h.source.multiple G).centered z) (by omega)
  omega

omit [CharZero K] in
theorem focus (hz : f.rootMultiplicity z = k) (hk : 0 < k) (hl : k < 5)
    (hv : Moment P Q G i v) (hi : i < 128)
    (h₀ : ∀ t, t ≠ z → 0 < f.rootMultiplicity t →
      Silent P (G*Q) 2 (f.rootMultiplicity t) 128 i t) :
    Value (center z P) (center z (G*Q)) (2*k) 128 i v := by
  obtain ⟨B,R,hh,rfl⟩ := hv
  obtain ⟨g,U,V,w,hg,hd,hgn,hf,hu,he,hw,hr⟩ := hh.at_root (h.denominator hh)
    h.monic h.degree hz (by decide) hk hl hi
  have hs : entry V i (2*(5-k)-1) = 0 := by
    by_contra hn
    obtain ⟨t,l,D,T,hk,_,hg',ht,hw',hD,hT⟩ := hu.local_pole (by omega) hi hn
    have ht' : t ≠ z := by
      intro eq
      rw [he,eq,order_pow hg.ne_zero,Polynomial.rootMultiplicity_eq_zero hgn] at hg'
      omega
    rw [h.first,order_pow h.monic.ne_zero] at ht
    clear hg'
    subst l
    exact hT (h₀ t ht' (Nat.pos_of_mul_pos_left hk) _ ⟨_,_,hw',hD,rfl⟩)
  rw [hs,add_zero] at hr
  exact hr.symm ▸ hw

end Side
end J2.Twin

module

public import J2.ThreeEightyFour.TwelveBounds
public import J2.ThreeEightyFour.TwelveNoDirection

/-! # Affine coordinates for the quartic and its two auxiliary equations -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {T B N D E S R : K[X]}


variable {c u v : K}

omit [CharZero K] [IsAlgClosed K] in
theorem Factors.change (h : Factors T D R) (hl : L.natDegree = 1)
    (ha : derivative L = C a) (hn : a ≠ 0) (hb : b ≠ 0) :
    Factors (C b*T.comp L) (D.comp L) (R.comp L) := by
  refine ⟨by rw [natDegree_comp,h.dr,hl,mul_one],by rw [natDegree_comp,h.dd,hl,mul_one],
    ?_,?_,?_⟩
  · obtain ⟨c,he,hc⟩ := h.first
    refine ⟨a*b*c,?_,mul_ne_zero (mul_ne_zero hn hb) hc⟩
    rw [map_mul,map_mul,← show (C c).comp L = C c from C_comp,← he]
    simp [equation,derivative_mul,derivative_comp,ha,mul_comp,sub_comp,ofNat_comp]
    ring
  · obtain ⟨W,hw⟩ := h.factor
    rw [hw,mul_comp]
    exact dvd_mul_right _ _
  · obtain ⟨W,hw⟩ := h.second
    refine ⟨W.comp L*C b*C a^2,?_⟩
    rw [show D.comp L*(W.comp L*C b*C a^2) = (D*W).comp L*C b*C a^2 by
      rw [mul_comp]; ring,← hw]
    simp [ode,derivative_mul,derivative_comp,ha,mul_comp,add_comp,ofNat_comp]
    ring

omit [IsAlgClosed K] in
theorem depress (ht : T.natDegree = 4) (hm : T.Monic) :
    ∃ t a b c : K, T.comp (X+C t) = depressed a b c := by
  let t := -T.coeff 3/4
  let a := (T.coeff 2-6*t^2)/2
  have hu : T.coeff 3 = -4*t := by unfold t; ring
  have hv : T.coeff 2 = 2*a+6*t^2 := by unfold a; ring
  refine ⟨t,a,T.coeff 1+4*a*t+4*t^3,T.coeff 0+T.coeff 1*t+2*a*t^2+3*t^4-a^2,?_⟩
  have hd : T.coeff 4 = 1 := ht ▸ hm.coeff_natDegree
  conv_lhs => rw [T.as_sum_range_C_mul_X_pow,ht]
  simp [Finset.sum_range_succ,hd,hu,hv,depressed,add_comp,mul_comp,pow_comp,map_ofNat]
  ring

theorem Gaps.nonzero (g : Gaps a b c) (h : Factors (depressed a b c) D R) :
    b ≠ 0 ∧ c ≠ 0 := by
  have hb : b ≠ 0 := by
    rintro rfl
    have hc : c = 0 := by simpa using g.second
    subst c
    obtain ⟨k,he,hk⟩ := h.first
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-a) (by decide : 0 < 2)
    have hh := congrArg (eval r) he
    simp [equation,depressed,derivative_pow,hr] at hh
    exact hk hh.symm
  exact ⟨hb,by rintro rfl; exact pow_ne_zero 5 hb (by simpa using g.first.symm)⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Gaps.scale (g : Gaps a b c) (u : K) : Gaps (u^2*a) (u^3*b) (u^4*c) where
  first := by linear_combination u^15*g.first
  second := by linear_combination u^16*g.second

omit [IsAlgClosed K] in
theorem Gaps.equal (g : Gaps a b b) (hb : b ≠ 0) :
    b = 40*(1-a) ∧ a^2+14*a-19 = 0 := by
  have hf : b = 40*(1-a) := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hb)
    linear_combination -g.first
  refine ⟨hf,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) (pow_ne_zero 4 hb))
  linear_combination g.second + b^4*hf

omit [CharZero K] [IsAlgClosed K] in
theorem depressed_scale (hu : u ≠ 0) :
    C (u^4)*(depressed a b c).comp (C u⁻¹*X) = depressed (u^2*a) (u^3*b) (u^4*c) := by
  have he : C u*C u⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hu,map_one]
  simp only [depressed,map_pow,map_mul,add_comp,mul_comp,pow_comp,C_comp,X_comp]
  linear_combination
    (X^4*((C u*C u⁻¹)^3+(C u*C u⁻¹)^2+C u*C u⁻¹+1)+
      2*X^2*C u^2*C a*(C u*C u⁻¹+1)+C u^3*C b*X)*he

def special (a : K) := depressed a (40*(1-a)) (40*(1-a))

theorem Column.special (h : Column P Q f J) (ha : Attached P Q)
    (hc : (group f 3).card = 4) :
    ∃ u : K, u^2+14*u-19 = 0 ∧ ∃ D R : K[X], Factors (Twelve.special u) D R := by
  obtain ⟨D,R,hf⟩ := h.factors ha hc
  obtain ⟨_,M,c,hm⟩ := h.four hc
  obtain ⟨t,a,b,d,ht⟩ := depress hm.da hm.am
  have h₁ := hf.change (natDegree_X_add_C t) (by simp : derivative (X+C t) = C (1:K))
    one_ne_zero one_ne_zero
  rw [map_one,one_mul,ht] at h₁
  have hl := hm.gap
  rw [mul_one] at hl
  have hs := shift_gap (R := M) (A := nodes (group f 3)) (by omega) t
  rw [ht] at hs
  have hg := gaps (R := M.comp (X+C t)) (by rw [natDegree_comp,hm.dr,natDegree_X_add_C]) hs
  obtain ⟨hb,hd⟩ := hg.nonzero h₁
  let u := b/d
  have hu := show u ≠ 0 from div_ne_zero hb hd
  have hw : u^4*d = u^3*b := by rw [pow_succ,mul_assoc,show u*d=b from div_mul_cancel₀ b hd]
  have hs' := hg.scale u
  rw [hw] at hs'
  obtain ⟨hv,he⟩ := hs'.equal (mul_ne_zero (pow_ne_zero 3 hu) hb)
  have h₂ := h₁.change (L := C u⁻¹*X)
    (by rw [natDegree_C_mul (inv_ne_zero hu),natDegree_X])
    (by simp [derivative_mul] : derivative (C u⁻¹*X) = C u⁻¹)
    (inv_ne_zero hu) (pow_ne_zero 4 hu)
  rw [depressed_scale hu,hw,hv] at h₂
  exact ⟨_,he,_,_,h₂⟩

end J2.ThreeEightyFour.Twelve

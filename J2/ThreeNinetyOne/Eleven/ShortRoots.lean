module

public import J2.ThreeNinetyOne.Eleven.ShortSplit
public import J2.ThreeNinetyOne.Eleven.SepticExtend

/-! # Two integral fourth roots through order fifty-four -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}

open Tangent

theorem same_root (hn : (4:K) ≠ 0) (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (hh : Agree n (f^4) (g^4)) : Agree n f g := by
  rw [Agree,show f^4-g^4 = (f^3+f^2*g+f*g^2+g^3)*(f-g) by ring] at hh
  rw [coeff_zero_eq_eval_zero] at hf hg
  exact (xpow_cancel (by norm_num [hf,hg]; exact hn)).mp hh

theorem Source.full (y : Source O f g h v z c e) : Agree 55 (h^4) f := by
  refine Agree.of_coeff fun i hi => ?_
  by_cases hj : i < 49
  · exact y.fourth.coeff hj
  rw [y.sys.fourth i (by omega) hi,coeff_eq_zero_of_natDegree_lt (y.df.trans_lt (by omega))]

/-- A root with constant coefficient one has integral coefficients
at every index where the fourth power is integral. -/
theorem integral_root [CharP (ResidueField O) 7] (hf : RedPoly O f F)
    (hg : g.coeff 0 = 1) (dg : g.natDegree < n) (he : Agree n (g^4) f) :
    ∃ G, RedPoly O g G ∧ G.coeff 0 = 1 ∧ Agree n (G^4) F := by
  have hr (i : ℕ) : ∃ B, Red O (g.coeff i) B := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : n ≤ i
      · rw [coeff_eq_zero_of_natDegree_lt (dg.trans_le hi)]
        exact ⟨_,Red.zero O⟩
      by_cases hz : i = 0
      · rw [hz,hg]; exact ⟨_,Red.one O⟩
      let r := g+X^i*C (-g.coeff i)
      have hx : ∀ j, ∃ A, j < i+1 → Red O (r.coeff j) A := by
        intro j
        by_cases hj : j < i
        · obtain ⟨A,hA⟩ := ih j hj
          exact ⟨A,fun _ => by simpa [r,coeff_X_pow_mul',hj.ne,not_le.mpr hj] using hA⟩
        refine ⟨0,fun hl => ?_⟩
        rw [show j = i by omega]
        simpa [r,coeff_X_pow_mul'] using Red.zero O
      choose s hs using hx
      have hr : Match (Red O) (i+1) r.coeff s := hs
      have hu := (residue_rules O).fourth hr i (Nat.lt_succ_self _)
      rw [pow4_eq] at hu
      refine ⟨_,((hf.coeff i).sub hu).divide (Red.ofNat O 4) (char_ne 4 (by decide)) _ ?_⟩
      rw [← he.coeff (by omega : i < n)]
      unfold r
      rw [Joint.shift_four hg _ (by omega)]
      ring
  obtain ⟨G,hG⟩ := RedPoly.of_integral (f:=g) (A:=O) fun i => (hr i).choose_spec.mem
  exact ⟨G,hG,(hG.coeff 0).eq (Red.one O) hg,(hG.pow 4).agree hf he⟩

theorem take_root [CharZero K] (hf : f.coeff 0 = 1) :
    ∃ g : K[X], g.coeff 0 = 1 ∧ g.natDegree < 55 ∧ Agree 55 (g^4) f := by
  rw [coeff_zero_eq_eval_zero] at hf
  obtain ⟨g,hg,dg⟩ := jet_truncate 1 (by decide : 0 < 4) (by decide : 0 < 55) hf
  exact ⟨g,by rw [coeff_zero_eq_eval_zero,hg.value],dg,by simpa only [pow_one] using hg.congr⟩

structure Roots (O : ValuationSubring K) (h r t l w : K[X]) (δ : K)
    (P H : Polynomial (ResidueField O)) : Prop where
  left : Agree 55 (l^4) r
  right : Agree 55 (w^4) t
  product : Agree 55 h (l*w)
  l0 : l.coeff 0 = 1
  w0 : w.coeff 0 = 1
  dw : w.natDegree < 55
  large : RedPoly O (Good.dilate δ w) H
  h0 : H.coeff 0 = 1
  pow : Agree 55 (H^4) P

theorem Split.roots [IsAlgClosed K] [CharZero K] [CharP (ResidueField O) 7]
    (hs : Split O f r t) (fr : Frame O f g δ P Q D) (y : Source O f g h v z c e) :
    ∃ l w H, Roots O h r t l w δ P H := by
  obtain ⟨l,hl,_,hr⟩ := take_root hs.one
  obtain ⟨w,hw,dw,ht⟩ := take_root hs.unit
  have hu := agree_dilate ht δ
  rw [map_pow] at hu
  obtain ⟨H,hh,h₀,hp⟩ := integral_root (hs.inner fr)
    (by rw [coeff_dilate,hw,pow_zero,one_mul]) ((Good.dilate_degree ..).trans_lt dw) hu
  refine ⟨l,w,H,hr,ht,?_,hl,hw,dw,hh,h₀,hp⟩
  apply same_root (by norm_num) y.sys.one (by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
      hl,hw,one_mul])
  rw [mul_pow]
  apply y.full.trans
  rw [hs.product]
  exact (hr.mul ht).symm

end Short

end J2.ThreeNinetyOne.Eleven

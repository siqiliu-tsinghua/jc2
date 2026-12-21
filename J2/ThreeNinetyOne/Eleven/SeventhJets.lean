module

public import J2.ThreeNinetyOne.Eleven.SevenPower

/-! # Precision obtained by two more seventh powers -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


theorem improve (hw : RedPoly O w W) (hb : Red O b a) :
    ∃ u U, RedPoly O u U ∧ (1+C (7*b)*w)^7 = 1+C (7*(7*b))*u := by
  have hd := ((Red.ofNat O 7).mul hb).const
  have h := hd.mul hw
  refine ⟨_,_,((((hb.const.mul (hd.pow 5)).mul (hw.pow 7))).add
    ((hw.mul ((RedPoly.one O).add h)).mul
      ((((RedPoly.one O).add h).add (h.pow 2)).pow 2))),?_⟩
  simp only [map_mul,map_ofNat]
  ring

theorem lift_cube (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1) :
    ∃ w W, RedPoly O w W ∧ Agree 49 (h^2401) (1+343*w) := by
  obtain ⟨r,R,hr,he⟩ := lift_basic hh h₀
  obtain ⟨s,S,hs,hs'⟩ := improve hr (Red.one O)
  obtain ⟨t,T,ht,ht'⟩ := improve hs (Red.ofNat O 7)
  norm_num at hs' ht'
  simp only [map_ofNat] at hs' ht'
  refine ⟨t,T,ht,?_⟩
  rw [show 2401 = 49*7*7 from rfl,pow_mul,pow_mul,← ht',← hs']
  exact (he.pow 7).pow 7

theorem cube_gap (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1) (hf : RedPoly O f F)
    (hf' : Agree 49 (h^4) f) (hg' : Agree 49 (h^5) g) :
    ∃ w W, RedPoly O w W ∧ Agree 49 (g^481) (f+343*w) := by
  obtain ⟨r,R,hr,he⟩ := lift_cube hh h₀
  refine ⟨_,_,hf.mul hr,?_⟩
  apply (hg'.symm.pow 481).trans
  rw [← pow_mul,show 5*481 = 4+2401 from rfl,pow_add,
    show f+343*(f*r) = f*(1+343*r) by ring]
  exact hf'.mul he

theorem taylor (hg : RedPoly O g G) (hr : RedPoly O r 0) (n : ℕ) :
    ∃ w, RedPoly O w ((n.choose 2:Polynomial (ResidueField O))*G^(n-2)) ∧
      (g+r)^n = g^n+(n:K[X])*g^(n-1)*r+r^2*w := by
  induction n with
  | zero =>
    refine ⟨0,?_,?_⟩
    · simpa using (RedPoly.nat O 0)
    simp
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hd := (hw.mul (hg.add hr)).add ((RedPoly.nat O n).mul (hg.pow (n-1)))
    rw [add_zero] at hd
    refine ⟨w*(g+r)+(n:K[X])*g^(n-1),?_,?_⟩
    · convert hd using 1
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.choose, Nat.choose_one_right,Nat.cast_add,Nat.add_sub_cancel]
        cases n with
        | zero => simp
        | succ n =>
          rw [show n+1+1+1-2 = n+1 by omega,show n+1+1-2 = n by omega,pow_succ]
          ring
    · rw [pow_succ,he,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      cases n with
      | zero => simp; ring
      | succ n => rw [Nat.add_sub_cancel,pow_succ g]; ring

end DoublePlus

end J2.ThreeNinetyOne.Eleven

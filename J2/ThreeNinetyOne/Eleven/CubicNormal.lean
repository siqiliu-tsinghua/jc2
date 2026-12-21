module

public import J2.ThreeNinetyOne.Eleven.CubicCases
public import J2.ThreeNinetyOne.Eleven.Rescale
public import J2.ThreeNinetyOne.Eleven.NoMixed

/-! # Unit normalization of the positive double jump -/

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


variable {u v z : K} {U V Z : ResidueField O}

theorem cubic_low (hg : g.coeff 0 = 1) (hg' : g.coeff 1 = 3) :
    Agree 4 g (cubic (g.coeff 2-3) (g.coeff 3-1-(g.coeff 2-3))) := by
  apply Agree.of_coeff
  intro i hi
  rw [cubic,coeff_add,coeff_add,lin_coeff,coeff_C_mul,coeff_mul_X_pow',coeff_X_pow]
  simp only [coeff_C_mul]
  interval_cases i <;> norm_num [hg,hg',linear,Nat.choose,coeff_one]

variable [CharP (ResidueField O) 7]

theorem next_power (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^i) (hk : i*38 = j+49*k) (hj : j ≤ 27) : G = L 1^j := by
  have hh := (x.root.coeff 0).eq (Red.one O) x.unit
  have hr := ((x.root.pow 4).agree x.small x.fourth).symm
  have ht := (x.root.pow 5).agree x.large x.fifth
  have he : Agree 49 (F^38) G := by
    apply (hr.pow 38).trans
    rw [show (H^4)^38 = H^5*(H^3)^49 by ring]
    simpa only [mul_one] using ht.mul (high_unit (unit_origin_pow hh 3))
  have ha : Agree 49 (F^38) (L 1^j) := by
    rw [hf,← pow_mul,hk,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using
      (Agree.refl (L 1^j)).mul ((high_unit (linear_zero 1)).pow k)
  exact short_eq (he.symm.trans ha) ((x.large.degree x.dg).trans_lt (by decide))
    ((lin_degree _ _).trans_lt (by omega))

theorem normalize (x : Lifted O f g h u v z F (L 1^3) H U V Z) :
    ∃ f' g' h' v' z', Lifted O f' g' h' u v' z' F (L 1^3) H U V Z ∧ g'.coeff 1 = 3 := by
  have hn : (3:ResidueField O) ≠ 0 := by
    exact_mod_cast show ((3:ℕ):ResidueField O) ≠ 0 by
      rw [Ne,CharP.cast_eq_zero_iff _ 7]; decide
  have hr := x.large.coeff 1
  norm_num [lin_coeff,Nat.choose] at hr
  have ha := (Red.ofNat O 3).mul (hr.inv hn)
  rw [mul_inv_cancel₀ hn] at ha
  have hx := x.scale ha one_ne_zero
  have hd (T : Polynomial (ResidueField O)) : Good.dilate 1 T = T := by
    ext i
    rw [coeff_dilate,one_pow,mul_one]
  rw [hd,hd,hd,one_mul,one_pow,one_mul] at hx
  refine ⟨_,_,_,_,_,hx,?_⟩
  rw [coeff_dilate,pow_one]
  have := hr.ne hn
  field_simp

omit [CharP (ResidueField O) 7] in
theorem chart (x : Lifted O f g h u v z F (L 1^3) H U V Z)
    (hg : g.coeff 1 = 3) : ∃ p q, Chart O f g p q := by
  have hz := (x.fifth.coeff (by decide : 0 < 49)).symm.trans (unit_origin_pow x.unit 5)
  have hp := (x.large.coeff 2).sub (Red.ofNat O 3)
  have hq := ((x.large.coeff 3).sub (Red.one O)).sub hp
  norm_num [lin_coeff,Nat.choose] at hp hq
  exact ⟨_,_,x.df,x.dg,x.large,hp,hq,cubic_low hz hg,
    cube_gap x.root x.unit x.small x.fourth x.fifth⟩

theorem normal (x : Lifted O f g h u v z F G H U V Z) (hf : F = L 1^22) :
    ∃ f' g' h' v' z' p q, Lifted O f' g' h' u v' z' F (L 1^3) H U V Z ∧
      Chart O f' g' p q := by
  have he := next_power (j:=3) (k:=17) x hf rfl (by decide)
  subst G
  obtain ⟨f',g',h',v',z',x',hg⟩ := normalize x
  obtain ⟨p,q,hc⟩ := chart x' hg
  exact ⟨_,_,_,_,_,_,_,x',hc⟩

end DoublePlus

end J2.ThreeNinetyOne.Eleven

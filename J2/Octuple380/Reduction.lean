module

public import J2.Octuple380.Dilation
public import J2.Good.Family

/-! # Reduction of the minors over a valuation ring -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open IsLocalRing Good GD
variable {O : ValuationSubring K}
  {F G T' : Polynomial (ResidueField O)}

theorem minors_reduce {x y z p q r e l : K} {X Y Z B P Q R E L : ResidueField O}
    (hx : Red O x X) (hy : Red O y Y) (hz : Red O z Z) (hb : Red O b B)
    (hp : Red O p P) (hq : Red O q Q) (hr : Red O r R) (he : Red O e E) (hl : Red O l L)
    (hm : minors x y z b p q r e l) : minors X Y Z B P Q R E L := by
  have h₁ : Red O (rowOne b p) (rowOne B P) :=
    (hb.pow 2).add ((Red.ofNat O 17).mul hp)
  have h₂ : Red O (rowTwo x b p q e) (rowTwo X B P Q E) :=
    ((hx.mul ((hb.pow 2).add ((Red.ofNat O 15).mul hp))).add
      ((Red.ofNat O 18).mul hq)).sub (((Red.ofNat O 4).mul hb).mul he)
  have h₃ : Red O (rowThree x y b p q r e l) (rowThree X Y B P Q R E L) :=
    ((Red.ofNat O 3).mul ((((hy.mul ((hb.pow 2).add ((Red.ofNat O 13).mul hp))).add
      (((Red.ofNat O 16).mul hx).mul hq)).add ((Red.ofNat O 19).mul hr)).sub
      (((Red.ofNat O 4).mul hb).mul hl))).add ((Red.ofNat O 7).mul (he.pow 2))
  have dy := (Red.ofNat O 2).mul hy
  have dz := (Red.ofNat O 9).mul hz
  exact ⟨(hx.mul h₂).eq (dy.mul h₁) hm.1,(hx.mul h₃).eq (dz.mul h₁) hm.2.1,
    (dy.mul h₃).eq (dz.mul h₂) hm.2.2⟩

theorem agree_red (hf : RedPoly O f F) (hg : RedPoly O g G) (h : Agree n f g) :
    Agree n F G :=
  Agree.of_coeff fun _ hi => (hf.coeff _).eq (hg.coeff _) (h.coeff hi)

theorem Compatible.red (h : Compatible f U H)
    (hf : RedPoly O f F) (hu : RedPoly O U G) (hh : RedPoly O H T') :
    Compatible F G T' := by
  have ht : RedPoly O (tail U H) (tail G T') :=
    ((RedPoly.ofNat O 9).mul (hu.pow 2)).sub (hu.mul hh)
  refine ⟨⟨by decide,(hf.eval (Red.zero O)).eq (Red.one O) h.jet.base,
    (hu.eval (Red.zero O)).eq (Red.one O) h.jet.value,
    agree_red (hu.pow _) (hf.pow _) h.jet.congr⟩,hu.degree h.du,
    agree_red (hf.mul hh) (((RedPoly.var O).mul hf.deriv).mul hu) h.logarithm,
    ((Red.ofNat O 9).mul (hu.coeff 19)).eq (hh.coeff 19) h.mark,?_⟩
  exact minors_reduce (hf.coeff 1) (hf.coeff 2) (hf.coeff 3) (hu.coeff 19)
    (((hu.coeff 19).pow 2).sub (ht.coeff 38)) (ht.coeff 39).neg (ht.coeff 40).neg
    (hh.coeff 20).neg ((hh.coeff 21).neg.sub ((hf.coeff 1).mul (hh.coeff 20))) h.vanish

theorem Compatible.reduce (h : Compatible f U H) (hf : RedPoly O f F) (hu : RedPoly O U G) :
    ∃ T, Compatible F G T := by
  obtain ⟨M,hM,hm⟩ := hf
  obtain ⟨N,hN,hn⟩ := hu
  have h₀ : M.coeff 0 = 1 := by
    apply O.subtype_injective
    rw [← coeff_map,hM,coeff_zero_eq_eval_zero,h.jet.base,map_one]
  have hl : Agree 41 (H*M.map O.subtype) ((X*derivative M*N).map O.subtype) := by
    rw [Polynomial.map_mul,Polynomial.map_mul,map_X,← derivative_map,hM,hN,mul_comm H]
    exact h.logarithm
  obtain ⟨R,hr⟩ := integral_jet O.subtype h₀ hl
  exact ⟨_,(h.change hr).red ⟨M,hM,hm⟩ ⟨N,hN,hn⟩ ⟨R,rfl,rfl⟩⟩

end J2.Octuple380

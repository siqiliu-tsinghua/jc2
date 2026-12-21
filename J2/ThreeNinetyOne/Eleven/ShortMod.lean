module

public import J2.ThreeNinetyOne.Eleven.ShortSolid
import J2.ThreeNinetyOne.Eleven.SevenPower

/-! # Truncated polynomial congruence over the valuation ring -/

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

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

theorem Cong7.symm (ha : Cong7 O a b) : Cong7 O b a := by
  obtain ⟨x,hx,he⟩ := ha.err
  exact ⟨ha.left,-x,neg_mem hx,by rw [he]; ring⟩

def Mod7 (O : ValuationSubring K) (n : ℕ) (f g : K[X]) :=
  Match (Cong7 O) n f.coeff g.coeff

namespace Mod7

theorem atIndex (hf : Mod7 O n f g) (hi : i < n) :
    Cong7 O (f.coeff i) (g.coeff i) := hf i hi

theorem refl (hf : RedPoly O f F) : Mod7 O n f f :=
  fun _ _ => Cong7.refl (hf.coeff _).mem

theorem add (hf : Mod7 O n f g) (hr : Mod7 O n r t) : Mod7 O n (f+r) (g+t) := by
  intro i hi
  rw [coeff_add,coeff_add]
  exact (hf i hi).add (hr i hi)

theorem mul (hf : Mod7 O n f g) (hr : Mod7 O n r t) : Mod7 O n (f*r) (g*t) := by
  have hh := (Cong7.rules O).times hf hr
  rwa [conv_eq,conv_eq] at hh

theorem pow (hf : Mod7 O n f g) (j : ℕ) : Mod7 O n (f^j) (g^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact refl (RedPoly.one O)
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul hf

theorem symm (hf : Mod7 O n f g) : Mod7 O n g f :=
  fun _ hi => (hf _ hi).symm

theorem trans (hf : Mod7 O n f g) (hg : Mod7 O n g h) : Mod7 O n f h :=
  fun _ hi => (hf _ hi).trans (hg _ hi)

theorem power (O : ValuationSubring K) : Mod7 O 49 ((1+X^7)^7) 1 := by
  obtain ⟨w,W,hw,he⟩ := DoubleMinus.seventh ((RedPoly.var O).pow 7)
  intro i hi
  rw [he,← pow_mul,coeff_add,coeff_add,coeff_X_pow,ite_eq_right (by omega),add_zero,
    coeff_ofNat_mul]
  exact ⟨((RedPoly.one O).coeff _).mem,_,(hw.coeff _).mem,rfl⟩

end Mod7

theorem Solid.root [CharP (ResidueField O) 7] [CharZero K] (hs : Solid O r c)
    (hh : Split O f r t) (hl : l.coeff 0 = 1) (he : Agree 55 (l^4) r) :
    Mod7 O 49 l (shell K) := by
  obtain ⟨x,hx⟩ := hs.active
  intro i hi
  obtain ⟨_,_,_,hu,_,_,hv,_⟩ := hx.parallel hh hl he i hi
  exact Cong7.make hu.mem hv.mem

theorem Profile.seven (pr : Profile O f g h r t l w v z c e W) (hi : i < 21) :
    Red O (v⁻¹^i*7) 0 := by
  have hh := (pr.stage.vel.pow (21-i)).mul pr.stage.frame.seven
  rw [zero_pow (by omega : 21-i ≠ 0),zero_mul] at hh
  have hn := pr.nz
  convert hh using 1
  rw [show v⁻¹^21 = v⁻¹^(21-i)*v⁻¹^i by rw [← pow_add,Nat.sub_add_cancel hi.le]]
  simp only [inv_pow]
  field_simp

end Short

end J2.ThreeNinetyOne.Eleven

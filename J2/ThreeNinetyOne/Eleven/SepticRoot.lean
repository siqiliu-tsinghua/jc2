module

public import J2.ThreeNinetyOne.Eleven.SingleModel
public import J2.Good.Horner

/-! # Normalizing the seventh coefficient of a residual seventh power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
local notation "L" => Good.linear

def exponent (tall : Bool) : ℕ := if tall then 21 else 7
def lead (tall : Bool) : ℕ := if tall then 6 else 2
def sample (tall : Bool) (i : ℕ) : ℤ :=
  (DoubleMinus.binom (2*exponent tall) i % 7 : ℕ)
def model (K : Type*) [Field K] (tall : Bool) (i : ℕ) : K := sample tall i

theorem model_eq [CharP K 7] (tall : Bool) (i : ℕ) :
    (L (1:K)^(2*exponent tall)).coeff i = model K tall i := by
  rw [model,sample,Int.cast_natCast,← CharP.natCast_eq_natCast_mod K 7]
  simp [DoubleMinus.binom_eq,lin_coeff]

theorem lead_eq (K : Type*) [Field K] (tall : Bool) :
    model K tall 7 = (lead tall : K) := by
  have he : sample tall 7 = (lead tall : ℤ) := by cases tall <;> rfl
  rw [model,he,Int.cast_natCast]

theorem lead_ne (K : Type*) [Field K] [CharP K 7] (tall : Bool) :
    (lead tall : K) ≠ 0 := char_ne _ (by cases tall <;> decide)

variable [CharP (ResidueField O) 7] {tall : Bool}

theorem root_shape (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^exponent tall) : Agree 49 H (L 1^(2*exponent tall)) := by
  have hh := (x.root.coeff 0).eq (Red.one O) x.unit
  have ha := ((x.root.pow 4).agree x.small x.fourth).symm
  have ht : Agree 49 (F^37) H := by
    apply (ha.pow 37).trans
    rw [show (H^4)^37 = H*(H^3)^49 by ring]
    simpa only [mul_one] using (Agree.refl H).mul (high_unit (unit_origin_pow hh 3))
  apply ht.symm.trans
  rw [hf,← pow_mul,show exponent tall*37 = 2*exponent tall+49*(5*(exponent tall/7))
    by cases tall <;> rfl,pow_add,pow_mul _ 49]
  simpa only [one_pow,mul_one] using
    (Agree.refl (L (1:ResidueField O)^(2*exponent tall))).mul
      ((high_unit (linear_zero 1)).pow (5*(exponent tall/7)))

theorem choose_scale [IsAlgClosed K] (ha : Red O a A) (hb : Red O b A)
    (hn : A ≠ 0) : ∃ c, Red O c 1 ∧ a*c^7 = b := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (b/a) (by decide : 0 < 7)
  have hm := hb.mul (ha.inv hn)
  rw [mul_inv_cancel₀ hn,← div_eq_mul_inv,← hc] at hm
  obtain ⟨C,hr,he⟩ := hm.root (by decide)
  have he' : C = 1 := by
    apply (frobenius (ResidueField O) 7).injective
    rw [map_one,frobenius_def,he]
  exact ⟨c,he' ▸ hr,by rw [hc,mul_div_cancel₀ _ (ha.ne hn)]⟩

theorem normalize [IsAlgClosed K] (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^exponent tall) :
    ∃ f' g' h' v' z' F' G' H',
      Lifted O f' g' h' u v' z' F' G' H' U V Z ∧ h'.coeff 7 = (lead tall:K) ∧
      Match (Red O) 49 h'.coeff (model (ResidueField O) tall) := by
  have hh (i : ℕ) (hi : i < 49) : Red O (h.coeff i) (model (ResidueField O) tall i) := by
    simpa only [(root_shape x hf).coeff hi,model_eq] using x.root.coeff i
  have hr := hh 7 (by decide)
  rw [lead_eq] at hr
  obtain ⟨c,hc,he⟩ := choose_scale hr (Red.nat O _) (lead_ne _ _)
  have hx := x.scale hc one_ne_zero
  rw [one_mul,one_pow,one_mul] at hx
  refine ⟨_,_,_,_,_,_,_,_,hx,by rw [coeff_dilate,he],?_⟩
  intro i hi
  rw [coeff_dilate]
  simpa only [one_pow,mul_one] using (hh i hi).mul (hc.pow i)

end Septic

end J2.ThreeNinetyOne.Eleven

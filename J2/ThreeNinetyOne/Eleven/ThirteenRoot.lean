module

public import J2.ThreeNinetyOne.Eleven.Thirteen98
public import J2.ThreeNinetyOne.Eleven.SepticExtend
public import J2.ThreeNinetyOne.Eleven.TangentDirection

/-! # Normalizing and extending the root above the thirteenth power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Septic
local notation "L" => Good.linear

def entry (j : ℕ) : ℤ :=
  (DoubleMinus.binom 40 (if j < 49 then j else j-49) % 7 : ℕ)

def shape (K : Type*) [Field K] (j : ℕ) : K := entry j

theorem cast_shape (K : Type*) [Field K] (j : ℕ) :
    pow4 (shape K) j = ((pow4 entry j:ℤ):K) :=
  ((cast_rules K).fourth (n:=j+1) (r:=entry) (s:=shape K)
    (fun _ _ => rfl) j (Nat.lt_succ_self j)).symm

theorem extra_entries : ∀ j : Fin 6, pow4 entry (49+j.val) % 7 = 0 := by
  decide +kernel

variable [CharP (ResidueField O) 7]

theorem root_shape (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^13) : Agree 49 H (L 1^(40)) := by
  have hh := (x.root.coeff 0).eq (Red.one O) x.unit
  have ha := ((x.root.pow 4).agree x.small x.fourth).symm
  have ht : Agree 49 (F^37) H := by
    apply (ha.pow 37).trans
    rw [show (H^4)^37 = H*(H^3)^49 by ring]
    simpa only [mul_one] using (Agree.refl H).mul (high_unit (unit_origin_pow hh 3))
  apply ht.symm.trans
  rw [hf,← pow_mul,show 13*37 = 40+49*9 from rfl,pow_add,pow_mul _ 49]
  simpa only [one_pow,mul_one] using
    (Agree.refl (L (1:ResidueField O)^(40))).mul
      ((high_unit (linear_zero 1)).pow 9)

theorem initial (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^13) : Match (Red O) 49 h.coeff (shape (ResidueField O)) := by
  intro i hi
  have hr := x.root.coeff i
  rw [(root_shape x hf).coeff hi,lin_coeff,one_pow,mul_one,
    CharP.natCast_eq_natCast_mod (ResidueField O) 7] at hr
  simpa only [shape,entry,ite_eq_left hi,DoubleMinus.binom_eq,Int.cast_natCast] using hr

theorem normalize (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^13) :
    ∃ f' g' h' v' z', Lifted O f' g' h' u v' z' F G H U V Z ∧ h'.coeff 1 = 5 := by
  have hr : Red O (h.coeff 1) 5 := by
    simpa only [shape,show entry 1 = 5 from rfl,Int.cast_ofNat] using initial x hf 1 (by decide)
  have hn : (5:ResidueField O) ≠ 0 := char_ne 5 (by decide)
  have ha := (Red.ofNat O 5).mul (hr.inv hn)
  rw [mul_inv_cancel₀ hn] at ha
  have hx := x.scale ha one_ne_zero
  rw [dilate_one,dilate_one,dilate_one,one_mul,one_pow,one_mul] at hx
  refine ⟨_,_,_,_,_,hx,?_⟩
  rw [coeff_dilate,pow_one]
  have := hr.ne hn
  field_simp

theorem extend (x : Simultaneous h v z c e)
    (hh : Match (Red O) 49 h.coeff (shape (ResidueField O))) :
    Match (Red O) 55 h.coeff (shape (ResidueField O)) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hn : i < 49
    · exact hh i hn
    let a : K := entry i
    let g := h+X^i*C (a-h.coeff i)
    have hg : Match (Red O) (i+1) g.coeff (shape (ResidueField O)) := by
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa [g,coeff_X_pow_mul',a,shape] using Red.int O (entry i)
      simpa [g,coeff_X_pow_mul',show ¬ i ≤ j by omega] using ih j (by omega) (by omega)
    have hr := (residue_rules O).fourth hg i (Nat.lt_succ_self _)
    have h₇ : ((pow4 (entry) i : ℤ):ResidueField O) = 0 := by
      have ha := extra_entries ⟨i-49,by omega⟩
      dsimp only at ha
      rw [Nat.add_sub_cancel' (by omega)] at ha
      obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero ha
      have hb : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
      rw [hk,Int.cast_mul,Int.cast_ofNat,hb,zero_mul]
    rw [cast_shape,h₇,pow4_eq] at hr
    unfold g at hr
    rw [Joint.shift_four x.one _ (by omega),x.fourth _ (by omega) hi,zero_add] at hr
    have hu := hr.mul ((Red.ofNat O 4).inv (char_ne 4 (by decide)))
    have hm := (Red.int O (entry i)).sub hu
    rw [zero_mul,sub_zero] at hm
    change Red O _ (_:ResidueField O) at hm
    change Red O (h.coeff i) (entry i)
    unfold a at hm
    have hn : (4:K) ≠ 0 := (Red.ofNat O 4).ne (char_ne 4 (by decide))
    convert hm using 1
    field_simp
    ring

/-- Exact data kept from the original characteristic-zero system. -/
structure Setup (O : ValuationSubring K) (f g h : K[X]) (u v z c e : K)
    (U V Z : ResidueField O) : Prop where
  sys : Simultaneous h (v/u) (z/u^2) c e
  root : Match (Red O) 55 h.coeff (shape (ResidueField O))
  first : h.coeff 1 = 5
  df : f.natDegree ≤ 22
  dg : g.natDegree ≤ 27
  fourth : Agree 49 (h^4) f
  fifth : Agree 49 (h^5) g
  extra : check98 f g = 0
  live : U ≠ 0 ∨ V ≠ 0 ∨ Z ≠ 0
  nz : u ≠ 0
  ru : Red O u U
  rv : Red O v V
  rz : Red O z Z

theorem setup [CharZero K] (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^13) : ∃ f g h v z c e, Setup O f g h u v z c e U V Z := by
  obtain ⟨f',g',h',v',z',y,h₁⟩ := normalize x hf
  obtain ⟨r,c,e,hh,hs⟩ := simultaneous y
  have hr : Match (Red O) 49 r.coeff (shape (ResidueField O)) :=
    fun i hi => by rw [← hh.coeff hi]; exact initial y hf i hi
  have h₄ := (hh.symm.pow 4).trans y.fourth
  have h₅ := (hh.symm.pow 5).trans y.fifth
  exact ⟨_,_,_,_,_,_,_,hs,extend hs hr,(hh.coeff (by decide : 1 < 49)).symm.trans h₁,
    y.df,y.dg,h₄,h₅,vanished y.df y.dg hs.one h₄ h₅,y.active,y.nonzero,y.ru,y.rv,y.rz⟩

end Thirteen

end J2.ThreeNinetyOne.Eleven

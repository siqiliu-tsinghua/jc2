module

public import J2.ThreeNinetyOne.Eleven.TangentInitial
public import J2.ThreeNinetyOne.Eleven.TangentTail
public import J2.ThreeNinetyOne.Eleven.Rescale

/-! # Normalization of the root and of the residual direction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open GD
local notation "L" => Good.linear

theorem dilate_one (h : K[X]) : Good.dilate 1 h = h := by
  ext i
  rw [coeff_dilate,one_pow,mul_one]

theorem speed (x : Lifted O f g h u v z F G H U V Z) (hr : Red O b B) (hn : B ≠ 0) :
    Lifted O f g h (b*u) (b*v) (b^2*z) F G H (B*U) (B*V) (B^2*Z) := by
  have hu := hr.ne hn
  refine ⟨x.small,x.large,x.root,x.unit,x.df,x.dg,x.fourth,x.fifth,mul_ne_zero hu x.nonzero,
    hr.mul x.ru,hr.mul x.rv,
    (hr.pow 2).mul x.rz,x.active.imp (mul_ne_zero hn)
      (fun e => e.imp (mul_ne_zero hn) (mul_ne_zero (pow_ne_zero _ hn))),?_,?_,?_,?_⟩
  · simpa only [dilate_one,map_one,mul_one,one_mul] using x.center.scale 1 b 1
  · simpa only [dilate_one,mul_one] using x.origin.scale one_ne_zero hu
  · obtain ⟨r,s,j,hj,hj'⟩ := x.second
    have ht := hj.scale 1 1 1 (pow_ne_zero 2 hu)
    rw [← second_scaled] at ht
    simp only [dilate_one,map_one,one_pow,mul_one,one_mul] at ht
    exact ⟨_,_,_,ht,div_ne_zero hj' (pow_ne_zero _ hu)⟩
  obtain ⟨r,s,j,hj,hj'⟩ := x.third
  have ht := hj.scale 1 1 1 (pow_ne_zero 3 hu)
  rw [← third_scaled] at ht
  simp only [dilate_one,map_one,one_pow,mul_one,one_mul] at ht
  exact ⟨_,_,_,ht,div_ne_zero hj' (pow_ne_zero _ hu)⟩

variable {small : Bool} [CharP (ResidueField O) 7]

theorem root_shape (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^(if small then 3 else 17 : ℕ)) :
    Match (Red O) 49 h.coeff (model (ResidueField O) small) := by
  have hh := (x.root.coeff 0).eq (Red.one O) x.unit
  have ha := ((x.root.pow 4).agree x.small x.fourth).symm
  have ht : Agree 49 (F^37) H := by
    apply (ha.pow 37).trans
    rw [show (H^4)^37 = H*(H^3)^49 by ring]
    simpa only [mul_one] using (Agree.refl H).mul (high_unit (unit_origin_pow hh 3))
  have hg : Agree 49 (F^37) (L 1^exponent small) := by
    rw [hf,← pow_mul,show (if small then 3 else 17 : ℕ)*37 =
      exponent small+49*(if small then 2 else 12) by cases small <;> rfl,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using
      (Agree.refl (L 1^exponent small)).mul ((high_unit (linear_zero 1)).pow
        (if small then 2 else 12))
  intro i hi
  have hu := x.root.coeff i
  rw [(ht.symm.trans hg).coeff hi,lin_coeff,one_pow,mul_one,
    CharP.natCast_eq_natCast_mod (ResidueField O) 7] at hu
  simpa only [model,sample,seed,DoubleMinus.binom_eq,Int.cast_natCast] using hu

theorem normalize_first (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^(if small then 3 else 17 : ℕ)) :
    ∃ f' g' h' v' z', Lifted O f' g' h' u v' z' F G H U V Z ∧ h'.coeff 1 = 6 := by
  have hn : (6:ResidueField O) ≠ 0 := by
    exact_mod_cast show ((6:ℕ):ResidueField O) ≠ 0 by
      rw [Ne,CharP.cast_eq_zero_iff _ 7]; decide
  have hr := root_shape x hf 1 (by decide)
  rw [(model_low _ small).2.1] at hr
  have ha := (Red.ofNat O 6).mul (hr.inv hn)
  rw [mul_inv_cancel₀ hn] at ha
  have hx := x.scale ha one_ne_zero
  rw [dilate_one,dilate_one,dilate_one,one_mul,one_pow,one_mul] at hx
  refine ⟨_,_,_,_,_,hx,?_⟩
  rw [coeff_dilate,pow_one]
  have := hr.ne hn
  field_simp

variable [CharZero K]

theorem second_direction (x : Lifted O f g h u v z F G H U V Z)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) small)) :
    U = V ∧ Z = 2*U^2 ∧ ∃ c : K, Red O c (4*U^2) ∧
      ∀ i < 10, low2 h.coeff u v z (2+i) = c*(37*38)*high2 h.coeff i := by
  obtain ⟨r,s,j,hj,hn⟩ := x.second
  let c := r.coeff 0 / j
  have he (i : ℕ) (hi : i < 10) :
      low2 h.coeff u v z (2+i) = c*(37*38)*high2 h.coeff i := by
    apply mul_left_cancel₀ hn
    rw [second_rows x.unit hj hi]
    unfold c
    field_simp
  have T := residue_rules O
  have hl := T.second (by decide) hh x.ru x.rv x.rz
  have ha := T.far2 hh
  have hb := (Red.ofNat O 37).mul (Red.ofNat O 38)
  have ht := hb.mul (ha 0 (by decide))
  rw [(terms _ small).1,mul_one] at ht
  have hc := (hl 2 (by decide)).divide ht (factor_ne _) c (by
    rw [show (2:ℕ) = 2+0 from rfl,he 0 (by decide)]
    ring)
  obtain ⟨hu,hz,hc'⟩ := direction small (c := _) (u:=U) (v:=V) (z:=Z)
    (fun i hi => (hl (2+i) (by omega)).eq ((hc.mul hb).mul (ha i (by omega))) (he i (by omega)))
  rw [hc'] at hc
  exact ⟨hu,hz,c,hc,he⟩

theorem normalize_speed (x : Lifted O f g h u v z F G H U V Z)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) small)) :
    ∃ v' z', Lifted O f g h 1 v' z' F G H 1 1 2 := by
  obtain ⟨hu,hz,-⟩ := second_direction x hh
  have hn : U ≠ 0 := by
    intro he
    have hv := x.active
    simp [← hu,hz,he] at hv
  have hx := speed x (x.ru.inv hn) (inv_ne_zero hn)
  have he : U⁻¹^2*Z = 2 := by
    rw [hz]
    field_simp
  rw [he,← hu,inv_mul_cancel₀ hn,inv_mul_cancel₀ (x.ru.ne hn)] at hx
  exact ⟨_,_,hx⟩

omit [CharZero K] in
theorem third_direction (x : Lifted O f g h 1 v z F G H 1 1 2)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) small)) :
    ∃ e : K, Red O e 0 ∧
      ∀ i < 9, e*low3 h.coeff 1 v z (3+i) = 31*32*33*high3 h.coeff i := by
  obtain ⟨r,s,j,hj,hn⟩ := x.third
  obtain ⟨-,-,-,ha,hb⟩ := terms (ResidueField O) small
  have T := residue_rules O
  have hl := T.third (by decide) hh x.ru x.rv x.rz 3 (by decide)
  have hm := T.far3 hh 0 (by decide)
  rw [hb] at hl
  rw [ha] at hm
  have hn₂ : (2:ResidueField O) ≠ 0 := by
    exact_mod_cast show ((2:ℕ):ResidueField O) ≠ 0 by
      rw [Ne,CharP.cast_eq_zero_iff _ 7]; decide
  have hr : r.coeff 0 ≠ 0 := by
    intro he
    have ht := third_rows x.unit hj (by decide : 0 < 9)
    rw [he,neg_zero,zero_mul,zero_mul] at ht
    exact mul_ne_zero hn (hl.ne hn₂) ht
  let e := j / (-r.coeff 0)
  have he (i : ℕ) (hi : i < 9) :
      e*low3 h.coeff 1 v z (3+i) = 31*32*33*high3 h.coeff i := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr hr)
    rw [← mul_assoc,show -r.coeff 0*e = j from mul_div_cancel₀ j (neg_ne_zero.mpr hr),
      third_rows x.unit hj hi,mul_assoc]
  have hc := ((((Red.ofNat O 31).mul (Red.ofNat O 32)).mul (Red.ofNat O 33)).mul hm).divide
    hl hn₂ e (by rw [mul_comm]; exact he 0 (by decide))
  exact ⟨e,by simpa only [mul_zero,zero_div] using hc,he⟩

end Tangent

end J2.ThreeNinetyOne.Eleven

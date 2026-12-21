module

public import J2.ThreeNinetyOne.Eleven.NoMixed

/-! # Removing seventh powers from the second equation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


variable [CharP K 7]

theorem radial_seven (t g : K[X]) : GD.radial (g*t^7) = GD.radial g*t^7 := by
  rw [GD.radial,GD.radial,derivative_mul,derivative_pow,CharP.cast_eq_zero K 7,map_zero]
  ring

theorem drift_seven (t g : K[X]) (u v : K) (e i : ℕ) :
    drift e i u v (g*t^7) = drift e i u v g*t^7 := by
  rw [drift,radial_seven,drift]
  ring

theorem second_seven (t g : K[X]) (u v z : K) :
    secondDrive (g*t^7) u v z = secondDrive g u v z*t^7 := by
  unfold secondDrive drive₂
  rw [drift_seven,drift_seven,radial_seven]
  ring

theorem Response.compact (hr : Response 7 37 38 h r s (secondDrive h u v z) J)
    (ht : t.coeff 0 = 1) (he : h = g*t^7) :
    Response 7 37 38 g r s (secondDrive g u v z) J := by
  subst h
  refine ⟨hr.dr,hr.ds,hr.deriv,?_,?_⟩
  · have hl := hr.low
    rw [mul_coeff_zero,unit_origin_pow ht 7,mul_one,mul_pow,← pow_mul] at hl
    apply hl.trans
    simpa only [mul_one] using (Agree.refl (C (r.coeff 0))).mul
      ((Agree.refl (g^7)).mul ((high_unit ht).lower (by decide : 37 ≤ 49)))
  have hn : (t^7).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,unit_origin_pow ht 7]
    exact one_ne_zero
  rw [Agree,← xpow_cancel hn]
  have hx := hr.equation
  rw [Agree,radial_seven,second_seven] at hx
  convert hx using 2
  ring

/-- The data of the second response, including its common scale and the
constraint from the first displacement. -/
structure TestRow (h : K[X]) (u v z : K) : Prop where
  unit : h.coeff 0 = 1
  active : u ≠ 0 ∨ v ≠ 0 ∨ z ≠ 0
  center : MeanAt h u v z
  second : Live 7 37 38 h (secondDrive h u v z)

theorem Direction.compact (x : Direction h u v z)
    (ht : t.coeff 0 = 1) (he : h = g*t^7) : TestRow g u v z := by
  have hu := x.unit
  rw [he,mul_coeff_zero,unit_origin_pow ht 7,mul_one] at hu
  obtain ⟨r,s,J,hr,hn⟩ := x.second
  refine ⟨hu,x.active,x.center.replace ?_,r,s,J,hr.compact ht he,hn⟩
  rw [he]
  simpa only [mul_one] using (Agree.refl g).mul (Mixed.low_mul t ht).symm

theorem MeanAt.short (hm : MeanAt h u v z) (hu : h.coeff 0 = 1) :
    missingMean (-drift 6 1 u v h*h^6) z := by
  obtain ⟨t,ht,hv⟩ := hm
  apply hv.congr
  apply (ht.symm.mul (Agree.refl (h^6))).trans
  rw [mul_assoc,← pow_succ']
  simpa only [mul_one] using (Agree.refl t).mul (Mixed.low_mul h hu)

omit [CharP K 7] in
theorem Response.exact_second (hr : Response 7 37 38 h r s (secondDrive h u v z) J)
    (hd : h.natDegree ≤ 8) :
    h*s-GD.radial h*r = C J*X^37*secondDrive h u v z := by
  have ds := hr.ds
  have dr := hr.dr
  have dh := (GD.radial_le h).trans hd
  have hh : grade h 8 (h.coeff 8) := ⟨hd,rfl⟩
  have du := ((hh.move 6 1 u v).move 6 0 u v).1
  apply short_eq hr.equation
  · apply Nat.lt_succ_iff.mpr
    compute_degree
    omega
  unfold secondDrive drive₂
  apply Nat.lt_succ_iff.mpr
  compute_degree
  omega

end J2.ThreeNinetyOne.Eleven

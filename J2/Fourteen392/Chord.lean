module

public import J2.Fourteen392.PairedNear

/-! # 保留近单根的实际立方幅和全部五个矩 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}


variable {ι : Type*} {A B : K[X]} {h η z₀ z₁ j₀ j₁ δ : K}
    {g k : ℕ → K} {v : K → K}
    {Z : Finset ι} {Y R : ι → K}

def notes (Z : Finset ι) (Y R : ι → K) (n : ℕ) := ∑ i ∈ Z, (Y i)⁻¹^(4-n)*R i

def slope (L : K[X]) (z : K) := z*(z-1)^4*eval z (derivative L)

structure Chord (Z : Finset ι) (Y R : ι → K) (J : K) : Prop where
  inj : Set.InjOn Y Z
  nz : ∀ i ∈ Z, Y i ≠ 0
  na : ∀ i ∈ Z, Y i ≠ 1
  simple : ∀ i ∈ Z, 12*R i^3*slope (sites Z Y) (Y i)^4 = -J*((sites Z Y).eval 0)^4
  joint : Compatible (unitPart (sites Z Y)) J (notes Z Y R)

theorem slope_ne {i' : ι} (hy : Set.InjOn Y Z) (hi : i' ∈ Z)
    (hz : Y i' ≠ 0) (ho : Y i' ≠ 1) : slope (sites Z Y) (Y i') ≠ 0 := by
  rw [slope,sites_derivative Y hi,gap]
  refine mul_ne_zero (mul_ne_zero hz (pow_ne_zero 4 (sub_ne_zero.mpr ho)))
    (Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun he => ?_)
  exact (Finset.mem_erase.mp hj).1 (hy (Finset.mem_erase.mp hj).2 hi he.symm)

theorem Prepared.power (hp : Prepared u A B h η z₀ z₁ j₀ j₁ δ g k v)
    (hn : 0 ∉ u) (ho : 1 ∉ u) (hi : i ∈ u) :
    12*v i^3 = -j₀*(mass u i*((i-1)⁻¹)^4)^4 := by
  have hz := sites_unit (V := u) (Y := id) (v := 0) (fun i hi he => hn ((show i = 0 from he) ▸ hi))
  have ha : i-1 ≠ 0 := sub_ne_zero.mpr fun he => ho (he ▸ hi)
  have hw : (i*(i-1)^4*eval i (derivative A))*(mass u i*((i-1)⁻¹)^4) = -1 := by
    rw [hp.normal,derivative_C_mul,eval_mul,eval_C,
      show eval i (derivative (sites u id)) = _ from sites_derivative id hi]
    calc
      _ = (mass u i*i*gap u id i)*((sites u id).eval 0)⁻¹ := by field_simp
      _ = _ := by rw [mass_gap hi,neg_mul,mul_inv_cancel₀ hz]
  rw [← hp.simple _ hi,mul_assoc,← mul_pow,hw]
  norm_num

theorem Paired29.amplitude [CharP (ResidueField O) 29] (p : Paired29 f u S T x y t a d c)
    (hp : Prepared u A B h η z₀ z₁ j₀ j₁ δ g k v)
    {J : ResidueField O} (hj : Red O j₀ J) (hi : i ∈ u) :
    ∃ b, Red O (v i) b ∧ (i ∉ T → b = 0) ∧
      (i ∈ T → 12*b^3*slope (sites (u ∩ T) (coord y)) (coord y i)^4 =
        -J*((sites (u ∩ T) (coord y)).eval 0)^4) := by
  have hn : (12:ResidueField O) ≠ 0 := nz29 12 (by decide)
  by_cases ht : i ∈ T
  · have hh := Finset.mem_inter.mpr ⟨hi,ht⟩
    have hl := sites_unit (fun j hj => p.nz hj)
    have he := slope_ne (p.inj.mono (show (↑(u ∩ T : Finset K) : Set K) ⊆ T from
      fun _ hx => (Finset.mem_inter.mp hx).2)) hh (p.nz hh) (p.na hh)
    have ha : RedPoly O A (unitPart (sites (u ∩ T) (coord y))) := hp.normal.symm ▸ p.polynomial
    have hr := p.local ht
    have hs : Red O (slope A i) (((sites (u ∩ T) (coord y)).eval 0)⁻¹ *
        slope (sites (u ∩ T) (coord y)) (coord y i)) := by
      have h₀ := (hr.mul ((hr.sub (Red.one O)).pow 4)).mul (ha.deriv.eval hr)
      rw [unitPart,derivative_C_mul,eval_mul,eval_C,
        mul_left_comm (coord y i*(coord y i-1)^4)] at h₀
      exact h₀
    have hg := hj.neg.divide ((Red.ofNat O 12).mul (hs.pow 4))
      (mul_ne_zero hn (pow_ne_zero 4 (mul_ne_zero (inv_ne_zero hl) he))) (v i^3)
      (by rw [mul_right_comm]; exact hp.simple _ hi)
    obtain ⟨b,hb,hb'⟩ := hg.root (by decide)
    refine ⟨b,hb,fun hn => (hn ht).elim,fun _ => ?_⟩
    rw [hb']
    field_simp
  have hv := hj.neg.mul ((p.far hi ht).pow 4)
  have hx := hv.divide (Red.ofNat O 12) hn _ (hp.power p.light.nz p.light.na hi)
  rw [zero_pow (by decide),mul_zero,zero_div] at hx
  exact ⟨0,hx.small_of_power (by decide),fun _ => rfl,fun h' => (ht h').elim⟩

theorem Paired29.chord [IsAlgClosed K] [CharP (ResidueField O) 29]
    (p : Paired29 f u S T x y t a d c)
    (hp : Prepared u A B h η z₀ z₁ j₀ j₁ δ g k v) :
    ∃ R J, Chord (u ∩ T) (coord y) R J := by
  obtain ⟨_,J,_,_,hj,_⟩ := LinearJet.red_angle hp.left O
  choose! R hR hfar hnear using fun i hi => p.amplitude hp hj (i := i) hi
  have hm (n : ℕ) (_hn : n ≤ 4) :
      Red O (mir u v n) (notes (u ∩ T) (coord y) R n) := by
    rw [notes,← Finset.sum_ite_mem]
    refine sum_red fun i hi => ?_
    have ht := ((p.inverse hi).pow (4-n)).mul (hR i hi)
    by_cases ho : i ∈ T
    · rw [ite_eq_left ho]
      rwa [ite_eq_left ho] at ht
    rw [ite_eq_right ho,hfar i hi ho,mul_zero] at ht
    rwa [ite_eq_right ho]
  have ha : RedPoly O A (unitPart (sites (u ∩ T) (coord y))) := hp.normal.symm ▸ p.polynomial
  have hn : eval 1 (unitPart (sites (u ∩ T) (coord y))) ≠ 0 := by
    rw [unitPart,eval_mul,eval_C]
    exact mul_ne_zero (inv_ne_zero (sites_unit (fun i hi => p.nz hi)))
      (sites_unit (fun i hi => p.na hi))
  obtain ⟨J',hJ,_,hc⟩ := hp.toJoined.project ha hp.ratio hn hm
  rw [hJ.unique hj] at hc
  refine ⟨R,J,fun i hi j hj => p.inj (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2,
    fun _ hi => p.nz hi,fun _ hi => p.na hi,fun i hi => ?_,hc⟩
  exact hnear i (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2

end J2.Fourteen392

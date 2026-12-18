module

public import J2.ClockReduction.Triple
public import J2.Twenty345.Column

/-! # Signed configurations at successive scales above five -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}

def ConstantUnit (V : Polynomial A) : Prop :=
  ∃ b : ResidueField A, b ≠ 0 ∧ V.map (residue A) = C b

theorem ConstantUnit.unit {V : Polynomial A} (h : ConstantUnit V) (r : A) :
    IsUnit (V.eval r) := by
  obtain ⟨b,hb,he⟩ := h
  rwa [← residue_ne_zero_iff_isUnit,← eval_map_apply,he,eval_C]

theorem constant_one (A : ValuationSubring K) : ConstantUnit (1 : Polynomial A) :=
  ⟨1,one_ne_zero,by rw [Polynomial.map_one,map_one]⟩

structure Patch (s : Finset ι) (x : ι → A) (m : ι → ℕ) (u : A) : Prop where
  upper : ∀ i ∈ s, m i ≤ 3
  distinct : Set.InjOn x s
  spread : Spread s (red x)
  ne : u ≠ 0
  clock : ∃ V : Polynomial A, ConstantUnit V ∧ Signed s x (sign m) u V

structure Zoom (t : Finset ι) (x y : ι → A) (a d : A) : Prop where
  scale : ∀ i ∈ t, x i = a+d*y i
  ne : d ≠ 0
  small : residue A d = 0

theorem Zoom.center (h : Zoom t x y a d) (hi : i ∈ t) : red x i = residue A a := by
  simp [red,h.scale i hi,h.small]

theorem image_of_card (ht : 0 < (fibre s (red x) z).card) : z ∈ s.image (red x) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ht
  exact Finset.mem_image.mpr ⟨i,mem_fibre.mp hi⟩

theorem fibre_card (hz : z ∈ s.image (red x)) : 0 < (fibre s (red x) z).card := by
  obtain ⟨i,hi⟩ := Finset.mem_image.mp hz
  exact Finset.card_pos.mpr ⟨i,mem_fibre.mpr hi⟩

namespace Patch
variable (h : Patch s x m u)
include h

theorem down (ht : t = fibre s (red x) z) (hc : 1 < t.card) :
    ∃ y a d v, Zoom t x y a d ∧ u = d^(t.card-1)*v ∧ Patch t y m v := by
  subst t
  have hs := fibre_sub s (red x) z
  have hi := h.distinct.mono hs
  obtain ⟨V,⟨b,hb,hb'⟩,hv⟩ := h.clock
  obtain ⟨U,_,hu,_,_,he⟩ := hv.restrict h.distinct hb' hb (image_of_card (by omega : 0 < (fibre s (red x) z).card))
  obtain ⟨y,a,d,ha,hd,hd',hy,hx⟩ := shrink hc hi (b := z) (fun i hi => (mem_fibre.mp hi).2)
  rw [← ha] at he
  obtain ⟨v,W,hu',hw,hw'⟩ := hu.contract (Finset.card_pos.mp (by omega)) hx hd hd' he
  refine ⟨y,a,d,v,⟨hx,hd,hd'⟩,hu',fun i hi => h.upper i (hs hi),?_,hy,
    right_ne_zero_of_mul (hu'.symm.trans_ne h.ne),W,⟨_,he,hw'⟩,hw⟩
  intro i hi' j hj e
  exact hi hi' hj (by rw [hx i hi',hx j hj,e])

theorem fibre_sum (ht : t = fibre s (red x) z) :
    u ∣ ((∑ i ∈ t, sign m i : ℤ) : A) := by
  subst t
  by_cases hz : z ∈ s.image (red x)
  · obtain ⟨V,⟨b,hb,hb'⟩,hv⟩ := h.clock
    obtain ⟨_,_,_,he,_,_⟩ := hv.restrict h.distinct hb' hb hz
    exact ⟨_,he⟩
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos (mt image_of_card hz)),Finset.sum_empty,
    Int.cast_zero]
  exact dvd_zero _

theorem extra (hi : i ∈ s) (hm : m i = 0) : Associated (5*gap s x i) u := by
  obtain ⟨V,hV,hv⟩ := h.clock
  have he := hv i hi
  norm_num [sign,hm] at he
  have hu := (hV.unit (x i)).neg
  have hh := (associated_mul_unit_right u _ hu).symm
  rw [mul_neg,← he,neg_neg] at hh
  exact hh

theorem five_dvd (hg : 0 < num s m 0) : 5 ∣ u := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hg
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  exact dvd_trans (dvd_mul_right _ _) (h.extra hi hm).dvd

theorem unit_clock (hu : IsUnit u) :
    Set.InjOn (red x) s ∧ ∃ r, r ≠ 0 ∧ Signed s (red x) (sign m) r (C 1) := by
  obtain ⟨V,⟨b,hb,hb'⟩,hv⟩ := h.clock
  have hn := (residue_ne_zero_iff_isUnit _).mpr hu
  have hw := hv.map (residue A)
  rw [hb'] at hw
  exact ⟨hw.injective hn hb,_,mul_ne_zero hn hb,fun i hi => by
    simpa only [eval_C,mul_one,red] using hw i hi⟩

variable [CharP (ResidueField A) 5]

theorem mass (hn : ¬ IsUnit u) (ht : t = fibre s (red x) z) :
    5 ∣ ∑ i ∈ t, m i := by
  obtain ⟨r,hr⟩ := h.fibre_sum ht
  have hz : residue A u = 0 := by
    by_contra he
    exact hn ((residue_ne_zero_iff_isUnit _).mp he)
  have hd : ((5:ℕ):ℤ) ∣ ∑ i ∈ t, sign m i := by
    rw [← CharP.intCast_eq_zero_iff (ResidueField A) 5,← map_intCast (residue A),hr,map_mul,hz,zero_mul]
  norm_num only [sum_signed,Nat.cast_ofNat] at hd
  omega

theorem small_unit (hc : s.card ≤ 6) (hu : ¬ (5:A) ∣ u) : IsUnit u := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨V,⟨b,hb,hb'⟩,hv⟩ := h.clock
  obtain ⟨z,hz,r,hr,he⟩ := hv.unit h.distinct hb' hb h.spread (p := 5) hc
  by_contra hn
  have hd := h.mass hn (z := z) rfl
  have hm : (5:ℤ) ∣ ∑ i ∈ fibre s (red x) z, sign m i := by
    rw [sum_signed]; omega
  obtain ⟨k,hk⟩ := hm
  rw [hk,Int.cast_mul,Int.cast_ofNat] at he
  exact hu (dvd_trans (Dvd.intro _ he) (associated_mul_unit_right _ _ hr).symm.dvd)

end Patch
end J2.Twenty345

module

public import J2.LogBlock.Lead
public import J2.Good.Horner

/-! # Comparing integral orders on a common scale -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}
variable {d x y z u v : O}

/-- Two integral elements of the same order. The two divisibilities also cover zero. -/
structure Level (x y : O) : Prop where
  dvd : x ∣ y
  rev : y ∣ x

theorem power_dvd (hn : 0 < n) (h : a^n ∣ b^n) : a ∣ b := by
  by_cases hb : b = 0
  · rw [hb];exact dvd_zero _
  rcases ValuationRing.dvd_total a b with he|⟨w,hw⟩
  · exact he
  rw [hw,mul_pow] at h
  obtain ⟨t,ht⟩ := h
  have hh := mul_left_cancel₀ (pow_ne_zero n hb)
    (show b^n*1 = b^n*(w^n*t) by rw [mul_one,← mul_assoc];exact ht)
  have hu : IsUnit w := (residue_ne_zero_iff_isUnit _).mp (by
    intro hz
    have he := congrArg red hh
    rw [map_one,map_mul,map_pow,hz,zero_pow hn.ne',zero_mul] at he
    exact one_ne_zero he)
  rw [hw]
  exact (mul_dvd_mul (dvd_refl b) hu.dvd : b*w ∣ b*1).trans (by rw [mul_one])

namespace Level

theorem refl (x : O) : Level x x := ⟨dvd_refl _,dvd_refl _⟩
theorem symm (h : Level x y) : Level y x := ⟨h.rev,h.dvd⟩

theorem trans (h : Level x y) (g : Level y z) : Level x z :=
  ⟨h.dvd.trans g.dvd,g.rev.trans h.rev⟩

theorem pow (h : Level x y) (n : ℕ) : Level (x^n) (y^n) :=
  ⟨pow_dvd_pow_of_dvd h.dvd n,pow_dvd_pow_of_dvd h.rev n⟩

theorem root (h : Level (x^n) (y^n)) (hn : 0 < n) : Level x y :=
  ⟨power_dvd hn h.dvd,power_dvd hn h.rev⟩

theorem mul (h : Level x y) (g : Level u v) : Level (x*u) (y*v) :=
  ⟨mul_dvd_mul h.dvd g.dvd,mul_dvd_mul h.rev g.rev⟩

theorem nz (h : Level x y) (hx : x ≠ 0) : y ≠ 0 := by
  intro hz
  have he := h.rev
  rw [hz,zero_dvd_iff] at he
  exact hx he

theorem of_unit (h : red u ≠ 0) (he : y = x*u) : Level x y := by
  rw [he]
  exact ⟨dvd_mul_right ..,(associated_mul_unit_left x u ((residue_ne_zero_iff_isUnit _).mp h)).dvd⟩

theorem factor (h : Level x y) (hn : x ≠ 0) : ∃ u : O, y = x*u ∧ red u ≠ 0 := by
  obtain ⟨u,hu⟩ := h.dvd
  obtain ⟨v,hv⟩ := h.rev
  refine ⟨u,hu,fun hz => ?_⟩
  have he : 1 = u*v := mul_left_cancel₀ hn (by rw [mul_one,← mul_assoc,← hu,← hv])
  apply one_ne_zero (α := E)
  rw [← map_one red,he,map_mul,hz,zero_mul]

theorem read (h : Level x (x*y)) (hx : x ≠ 0) : red y ≠ 0 := by
  obtain ⟨u,hu,hn⟩ := h.factor hx
  rwa [mul_left_cancel₀ hx hu]

end Level

structure Gauge (O : ValuationSubring K) (n : ℕ) where
  π : O
  nz : π ≠ 0
  low : residue O π = 0
  step : π^n = 5

theorem gauge [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]
    (hn : 0 < n) : Nonempty (Gauge O n) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) hn
  have hr : Good.Red O (t^n) 0 := ⟨5,by change O.subtype 5 = _;rw [ht,map_ofNat],by
    rw [map_ofNat]
    simpa using CharP.cast_eq_zero E 5⟩
  obtain ⟨r,⟨π,hπ,hπ'⟩,hr'⟩ := hr.root hn
  have he : π^n = 5 := by
    apply O.subtype_injective
    rw [map_pow,map_ofNat]
    exact (congrArg (· ^ n) hπ).trans ht
  refine ⟨⟨π,?_,hπ'.trans (eq_zero_of_pow_eq_zero hr'),he⟩⟩
  intro hz
  rw [hz,zero_pow hn.ne'] at he
  norm_num at he

namespace Gauge
variable (r : Gauge O n)

theorem char [CharP (ResidueField O) 5] (hi : 0 < i) (hj : i ≤ n) :
    CharP (Cut r.π i) 5 := char5 r.low hi ((pow_dvd_pow _ hj).trans (by rw [r.step]))

theorem bound (h : 5 ∣ x^m) (hm : 0 < m) (hi : i*m ≤ n) : r.π^i ∣ x := by
  apply power_dvd hm
  rw [← pow_mul]
  exact (pow_dvd_pow _ hi).trans (by rw [r.step];exact h)

theorem order (h : Level 5 (x^m)) (hm : 0 < m) (hi : i*m = n) : Level (r.π^i) x := by
  apply Level.root _ hm
  rw [← pow_mul,hi,r.step]
  exact h

theorem vanish_five (hi : i ≤ n) : proj r.π i 5 = 0 := by
  rw [vanish,← r.step]
  exact pow_dvd_pow _ hi

theorem residue (h : r.π^i ∣ x) (hi : 0 < i) : red x = 0 :=
  cut_unit r.low ((dvd_pow_self _ hi.ne').trans h)

theorem lift (hi : i < j) (he : proj r.π j x = proj r.π j r.π^i*proj r.π j y)
    (hy : red y ≠ 0) : Level (r.π^i) x := by
  obtain ⟨u,hu,hr⟩ := cut_factor r.low hi he
  exact Level.of_unit (hr.trans_ne hy) hu

theorem deep (hi : i < j) (he : r.π^j ∣ r.π^i*x) : red x = 0 :=
  cut_read r.nz r.low hi (by rw [← map_pow,← map_mul,vanish];exact he)

theorem zero (hi : i ≤ j) : proj r.π i r.π^j = 0 := by
  rw [← map_pow,vanish]
  exact pow_dvd_pow _ hi

end Gauge

theorem Zoom.level {w : Zoom e P Q (5*u) U} (hu : red u ≠ 0) (hw : red w.d ≠ 0) :
    Level 5 (w.ρ^height e P.natDegree Q.natDegree) :=
  (Level.of_unit hu rfl).trans (Level.of_unit hw w.source).symm

theorem Scale.divides (h : Scale ρ P U) (hn : ρ ≠ 0) (hr : a^i ∣ ρ)
    (hj : j ≤ i*(P.natDegree-m)) : a^j ∣ P.coeff m := by
  rw [h.coeff hn]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow a hj).trans
    (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hr _)) _

theorem Scale.lead (h : Scale ρ P U) (hn : ρ ≠ 0) (hr : Level (a^i) ρ)
    (hj : j = i*(P.natDegree-m)) (hu : red (U.coeff m) ≠ 0) :
    Level (a^j) (P.coeff m) := by
  rw [hj,pow_mul,h.coeff hn]
  exact (hr.pow _).trans (Level.of_unit hu rfl)

theorem Scale.silent (h : Scale ρ P U) (hn : ρ ≠ 0) (hr : Level (a^i) ρ) (ha : red a = 0)
    (hj : i*(P.natDegree-m) < j) (hd : a^j ∣ P.coeff m) :
    red (U.coeff m) = 0 := by
  let k := P.natDegree-m
  have hx : ρ^k*a ∣ a^j := by
    have ht := (hr.pow k).rev
    rw [← pow_mul] at ht
    exact (mul_dvd_mul ht (dvd_refl a)).trans (by rw [← pow_succ];exact pow_dvd_pow _ hj)
  rw [h.coeff hn] at hd
  exact cut_unit ha ((mul_dvd_mul_iff_left (pow_ne_zero k hn)).mp (hx.trans hd))

end J2.LogBlock

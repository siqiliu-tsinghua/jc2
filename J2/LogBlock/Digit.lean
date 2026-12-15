module

public import J2.LogBlock.Order

/-! # Residues of coefficients divided by specified powers -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}
variable {d x y z u v : O}
variable {r : Gauge O n} {s t l : ResidueField O}

/-- The residue of a quotient by the specified power of the common scale.
The residue can vanish, so the statement includes a lower bound. -/
def Digit (r : Gauge O n) (i : ℕ) (x : O) (s : E) : Prop :=
  ∃ y : O, x = r.π^i*y ∧ red y = s

namespace Digit

theorem dvd (h : Digit r i x s) : r.π^i ∣ x := by
  obtain ⟨y,hy,_⟩ := h
  exact ⟨_,hy⟩

theorem level (h : Digit r i x s) (hs : s ≠ 0) : Level (r.π^i) x := by
  obtain ⟨y,hy,hr⟩ := h
  exact Level.of_unit (hr.trans_ne hs) hy

theorem unique (h : Digit r i x s) (h' : Digit r i x t) : s = t := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := h'
  rw [mul_left_cancel₀ (pow_ne_zero i r.nz) (hu.symm.trans hv)]

theorem base (r : Gauge O n) (x : O) : Digit r 0 x (red x) :=
  ⟨x,by rw [pow_zero,one_mul],rfl⟩

theorem scale (r : Gauge O n) (i : ℕ) (x : O) : Digit r i (r.π^i*x) (red x) := ⟨x,rfl,rfl⟩

theorem power (r : Gauge O n) (i : ℕ) : Digit r i (r.π^i) 1 :=
  ⟨1,by rw [mul_one],map_one _⟩

theorem zero (r : Gauge O n) (i : ℕ) : Digit r i 0 0 := ⟨0,by rw [mul_zero],map_zero _⟩

theorem of_zero (h : Digit r i x s) (hx : x = 0) : s = 0 := h.unique (hx ▸ zero _ _)

theorem deep (hi : i < j) (hx : r.π^j ∣ x) : Digit r i x 0 := by
  obtain ⟨v,rfl⟩ := (pow_dvd_pow r.π hi.le).trans hx
  exact ⟨v,rfl,r.deep hi hx⟩

theorem of_cut (hi : i < j) (hr : red y = s)
    (he : proj r.π j x = proj r.π j r.π^i*proj r.π j y) : Digit r i x s := by
  obtain ⟨z,hz,hz'⟩ := cut_factor r.low hi he
  exact ⟨z,hz,hz'.trans hr⟩

theorem add (h : Digit r i x s) (h' : Digit r i y t) : Digit r i (x+y) (s+t) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a+b,by ring,map_add ..⟩

theorem sub (h : Digit r i x s) (h' : Digit r i y t) : Digit r i (x-y) (s-t) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a-b,by ring,map_sub ..⟩

theorem congr (h : Digit r i x s) (hi : i < j)
    (he : proj r.π j y = proj r.π j x) : Digit r i y s := by
  have ht := (deep hi (same_cut.mp he)).add h
  rwa [sub_add_cancel,zero_add] at ht

theorem mul (h : Digit r i x s) (h' : Digit r j y t) : Digit r (i+j) (x*y) (s*t) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a*b,by rw [pow_add];ring,map_mul ..⟩

theorem mul_left (h : Digit r i x s) (u : O) : Digit r i (u*x) (red u*s) := by
  simpa only [zero_add] using (base r u).mul h

theorem mul_right (h : Digit r i x s) (u : O) : Digit r i (x*u) (s*red u) :=
  h.mul (base r u)

theorem pow (h : Digit r i x s) (j : ℕ) : Digit r (i*j) (x^j) (s^j) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a^j,by rw [mul_pow,pow_mul],map_pow ..⟩

theorem div_right (h : Digit r (i+j) (x*y) s) (hx : Digit r i x t) (ht : t ≠ 0) :
    ∃ l : E, Digit r j y l ∧ t*l = s := by
  have hd := h.dvd
  rw [pow_add] at hd
  have hy : r.π^j ∣ y :=
    (mul_dvd_mul_iff_left ((hx.level ht).nz (pow_ne_zero i r.nz))).mp
      ((mul_dvd_mul (hx.level ht).rev (dvd_refl _)).trans hd)
  obtain ⟨u,rfl⟩ := hy
  exact ⟨_,scale ..,(hx.mul (scale ..)).unique h⟩

end Digit

theorem Level.digit (h : Level (r.π^i) x) : ∃ s : E, s ≠ 0 ∧ Digit r i x s := by
  obtain ⟨v,hv,hr⟩ := h.factor (pow_ne_zero i r.nz)
  exact ⟨_,hr,v,hv,rfl⟩

theorem Level.congr (h : Level (r.π^i) x) (hi : i < j)
    (he : proj r.π j y = proj r.π j x) : Level (r.π^i) y := by
  obtain ⟨s,hs,hx⟩ := h.digit
  exact (hx.congr hi he).level hs

theorem Level.cancel (h : Level (x*y) (x*z)) (hn : x ≠ 0) : Level y z :=
  ⟨(mul_dvd_mul_iff_left hn).mp h.dvd,(mul_dvd_mul_iff_left hn).mp h.rev⟩

theorem Gauge.digit (r : Gauge O n) (hd : r.π^i ∣ x) : ∃ s : E, Digit r i x s := by
  obtain ⟨v,rfl⟩ := hd
  exact ⟨_,Digit.scale ..⟩

end J2.LogBlock

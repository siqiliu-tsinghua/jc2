module

public import J2.ThreeEightyFour.AtlasScale

/-! # The common coordinate for the degree-six and degree-seven quotients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial TwoForty.Fifteen

variable {K : Type*} [Field K] {A D L f U V H e Z w c g R : K[X]} {p q m n : ℕ} {d t k u y b r i s : K}

def w₀ {T : Type*} [CommRing T] (k : T) := 1+8*k^2
def c₀ {T : Type*} [CommRing T] (k : T) := 20+24*k+64*k^3
def r₀ {T : Type*} [CommRing T] (k u : T) := k-u*w₀ k
def offset {T : Type*} [CommRing T] (k u : T) := w₀ k-u*c₀ k
def rem₀ {T : Type*} [CommRing T] (k u : T) := 1+8*u^2*w₀ k-16*u*k

structure Mark (q : ℕ) (k u y b r : K) : Prop where
  nz : y ≠ 0
  six : q = 6 → b = 0 ∧ r = 0
  seven : q = 7 → b ≠ 0 ∧ 4*(r-offset k u) = 81*y

def line (a z : K) : K[X] := C a+C z*X

/-- The five scalar parameters determine the whole angle. -/
def Marked (A D L f U V Z w : K[X]) (k u y b r : K) : Prop :=
  Profile A D L f U V (line (1-k) y⁻¹) Z w (line (c₀ k) b) (C u+X)
    (line (r₀ k u) r) (rem₀ k u) (offset k u)

theorem zoom_line (h : g.natDegree ≤ 1) (s i : K) :
    zoom s i g = line (i*g.eval 0) (i*s*g.coeff 1) := by
  rw [zoom,show Good.dilate s = dilate s from rfl,dilate_linear h,line]
  simp only [map_mul]
  ring

variable [CharP K p]

theorem Ladder.marked (h : Ladder q U V H e Z w c g R d t)
    (a : Blocks q A D L f U V H) (hs : -9*f = w+8*e*V+8*e*Z)
    (hc : c = 108*L+144*e*f+64*e^2*V-8*e*w) (hp : 40 < p) (n : (257:K) ≠ 0) :
    ∃ (s i k u y b r : K) (L' f' U' V' Z' w' : K[X]),
      s ≠ 0 ∧ i ≠ 0 ∧ Mark q k u y b r ∧
      Marked (zoom s (i^2) A) (zoom s (i^3) D) L' f' U' V' Z' w' k u y b r := by
  let l := L.eval 0
  have hl : l ≠ 0 := by
    rcases h.range with hq|hq
    · exact a.base_ne hp (by have := h.dh; omega)
    · subst q; exact h.base a hs hc hp n
  have ng := slope_ne h.dg
  have ne := slope_ne h.de
  have dc : c.natDegree ≤ 1 := by have := h.dc; have := h.range; omega
  have dr : R.natDegree ≤ 1 := by have := h.dr; have := h.range; omega
  let s := l/g.coeff 1
  let i := l⁻¹
  let k := 1-l*e.eval 0
  let u := i*g.eval 0
  let y := i^2*g.coeff 1/e.coeff 1
  let b := c.coeff 1/g.coeff 1
  let r := i^2*R.coeff 1/g.coeff 1
  have hi : i ≠ 0 := inv_ne_zero hl
  have hy : y ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hi) ng) ne
  have hex : dilate s e = C i*line (1-k) y⁻¹ := by
    rw [dilate_linear h.de.le,line,mul_add,← mul_assoc,← map_mul,← map_mul]
    have h₀ : i*(1-k) = e.eval 0 := by dsimp only [k,i]; field_simp;ring
    have h₁ : i*y⁻¹ = s*e.coeff 1 := by dsimp only [y,s,i]; field_simp
    rw [h₀,h₁]
  obtain ⟨hz,hw,hv,hr,ht,hd⟩ := h.values a hs hc
  change Z.eval 0 = l^3*k at hz
  change w.eval 0 = l^2*w₀ k at hw
  change c.eval 0 = l*c₀ k at hv
  have ht' : i^2*t = offset k u := by
    rw [ht,hw,hv]
    unfold offset u i
    field_simp
  have hd' : i^4*d = rem₀ k u := by
    rw [hd,hw,hz]
    change i^4*(l^4+_ - _) = _
    unfold rem₀ u i
    field_simp
  have hg' : zoom s i g = C u+X := by
    rw [zoom_line h.dg.le,line,show i*s*g.coeff 1 = 1 by unfold s i; field_simp,
      map_one,one_mul]
  have hc' : zoom s i c = line (c₀ k) b := by
    rw [zoom_line dc,hv,show i*(l*c₀ k) = c₀ k by unfold i; field_simp,
      show i*s*c.coeff 1 = b by unfold s i b; field_simp]
  have hr' : zoom s (i^3) R = line (r₀ k u) r := by
    rw [zoom_line dr,hr,hz,hw,show i^3*(l^3*k-g.eval 0*(l^2*w₀ k)) = r₀ k u by
      unfold r₀ u i; field_simp,show i^3*s*R.coeff 1 = r by unfold s r i; field_simp]
  have hq := (h.profile a hs hc).scale hex
  rw [hg',hc',hr',ht',hd'] at hq
  refine ⟨s,i,k,u,y,b,r,_,_,_,_,_,_,div_ne_zero hl ng,hi,⟨hy,?_,?_⟩,hq⟩
  · intro hq'
    have c1 := coeff_eq_zero_of_natDegree_lt (show c.natDegree < 1 by have := h.dc; omega)
    have r1 := coeff_eq_zero_of_natDegree_lt (show R.natDegree < 1 by have := h.dr; omega)
    simp [b,r,c1,r1]
  · intro hq'
    subst q
    refine ⟨div_ne_zero (slope_ne h.dc) ng,?_⟩
    rw [← ht']
    dsimp only [r,y]
    field_simp
    linear_combination h.slope hp

end J2.ThreeEightyFour.Atlas

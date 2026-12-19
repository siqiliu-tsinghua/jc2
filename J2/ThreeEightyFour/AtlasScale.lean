module

public import J2.ThreeEightyFour.AtlasBase

/-! # Rescaling the long angular equations -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial TwoForty.Fifteen

variable {K : Type*} [Field K] {A D L f U V H e Z w c g R : K[X]} {p q m n : ℕ} {d t k u y b r i s : K}

/-- A polynomial expression valid before and after scaling. -/
def foldedValue {T : Type*} [CommRing T] (e g w c R d t : T) : T :=
  w*(8*d*e^2+8*e*(R-t*g)-t-216*g^2)+c*(d*e+R)-64*e^2*R^2-16*e*R*t-432*g*R-27*d

/-- Reconstruction in the order w, Z, U, V, f, L, A, D. -/
structure Profile (A D L f U V e Z w c g R : K[X]) (d t : K) : Prop where
  ww : w = g*c+C t
  zz : Z = g*w+R
  uu : U = 8*g^2*w+16*g*R+C d
  vv : V = e*U+Z
  ff : -9*f = w+8*e*V+8*e*Z
  ll : c = 108*L+144*e*f+64*e^2*V-8*e*w
  aa : A = L^2+f
  dd : 2*D = 2*L^3+3*L*f+V
  relation : foldedValue e g w c R (C d) (C t) = 0

theorem Ladder.profile (h : Ladder q U V H e Z w c g R d t)
    (a : Blocks q A D L f U V H) (hs : -9*f = w+8*e*V+8*e*Z)
    (hc : c = 108*L+144*e*f+64*e^2*V-8*e*w) :
    Profile A D L f U V e Z w c g R d t := by
  refine ⟨h.ww,h.divide,h.uu,h.first,hs,hc,a.first,a.second,?_⟩
  unfold foldedValue
  have hs := h.equation
  rw [h.hh,h.uu] at hs
  linear_combination hs

theorem Profile.scale (h : Profile A D L f U V e Z w c g R d t)
    {s i : K} {E : K[X]} (he : dilate s e = C i*E) :
    Profile (zoom s (i^2) A) (zoom s (i^3) D) (zoom s i L) (zoom s (i^2) f)
      (zoom s (i^4) U) (zoom s (i^3) V) E (zoom s (i^3) Z)
      (zoom s (i^2) w) (zoom s i c) (zoom s i g) (zoom s (i^3) R) (i^4*d) (i^2*t) := by
  have hf := congrArg (dilate s) h.ff
  have hd := congrArg (dilate s) h.dd
  have hs := congrArg (dilate s) h.relation
  simp only [foldedValue,map_sub,map_add,map_mul,map_pow,map_zero,map_neg,map_ofNat,
    dilate_C,he] at hf hd hs
  constructor <;> simp only [zoom,show Good.dilate s = dilate s from rfl,
    map_pow,map_mul,foldedValue]
  · rw [h.ww,map_add,map_mul,dilate_C]; ring
  · rw [h.zz,map_add,map_mul]; ring
  · simp only [h.uu,map_add,map_mul,map_ofNat,map_pow,dilate_C]; ring
  · rw [h.vv,map_add,map_mul,he]; ring
  · linear_combination C i^2*hf
  · simp only [h.ll,map_sub,map_add,map_mul,map_ofNat,map_pow,he]; ring
  · rw [h.aa,map_add,map_pow]; ring
  · linear_combination C i^3*hd
  · linear_combination C i^4*hs

end J2.ThreeEightyFour.Atlas

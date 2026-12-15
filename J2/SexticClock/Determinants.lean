module

public import J2.SexticClock.Eliminate

/-! # One of two determinant polynomials must vanish at the logarithmic derivative -/

@[expose] public section
noncomputable section
namespace J2.SexticClock

variable {K L : Type*} [CommRing K] [CommRing L] {x a b : K}

def aux (x : K) := ((low₁ x).scale (786*x-296)).add ((low₂ x).scale 2275)

def squareA (x : K) := (low₁ x).scale (897*273)
def productAB (x : K) := (aux x).scale 273
def squareB (x : K) :=
  (((low₁ x).scale (897*(1048*x+1772))).add ((aux x).scale (524*x-960))).add
    ((low₃ x).scale (2275*897))

def oddDet (x : K) := Row.det (odd₁ x) (odd₂ x) (odd₃ x)
def evenDet (x : K) := test (squareA x) (productAB x) (squareB x) (2275*897*273)

theorem odd_map (φ : K →+* L) (x : K) : φ (oddDet x) = oddDet (φ x) := by
  rw [oddDet,Row.det_map]
  simp [oddDet,odd₁,odd₂,odd₃,Row.map,map_ofNat]

theorem even_map (φ : K →+* L) (x : K) : φ (evenDet x) = evenDet (φ x) := by
  rw [evenDet,test_map]
  simp only [evenDet,squareA,squareB,productAB,aux,Row.map_add,Row.map_scale,
    map_add,map_mul,map_ofNat,map_sub]
  simp [low₁,low₂,low₃,Row.map,map_ofNat]

theorem even_zero (h : System x a b 0) : evenDet x = 0 := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := h
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,add_zero] at ha hb hc
  have he : (aux x).atPair a b = 2275*897*a*b := by
    rw [aux,Row.at_add,Row.at_scale,Row.at_scale,ha]
    linear_combination 2275*hb
  unfold evenDet
  apply test_zero (a := a) (b := b)
  · rw [squareA,Row.at_scale,ha]; ring
  · rw [productAB,Row.at_scale,he]; ring
  · rw [squareB,Row.at_add,Row.at_add,Row.at_scale,Row.at_scale,Row.at_scale,he,ha]
    linear_combination 2275*897*hc

theorem System.zero {F : Type*} [Field F] {x a b c : F} (h : System x a b c) :
    oddDet x = 0 ∨ evenDet x = 0 := by
  by_cases hc : c = 0
  · subst c
    exact .inr (even_zero h)
  exact .inl (Row.singular _ _ _ ((mul_eq_zero.mp h.left).resolve_left hc)
    ((mul_eq_zero.mp h.middle).resolve_left hc) ((mul_eq_zero.mp h.right).resolve_left hc))

end J2.SexticClock

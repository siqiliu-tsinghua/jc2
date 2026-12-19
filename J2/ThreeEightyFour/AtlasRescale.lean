module

public import J2.ThreeEightyFour.AtlasLower

/-! # Rescaling the remaining polynomial coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial TwoForty.Fifteen Good

variable {K : Type*} [Field K] {A B T D E F G N P : K[X]} {J L u a c : K} {p q n : ℕ}

theorem zoom_variation (s a v : K) (j : ℕ) :
    variation j (zoom s a A) (zoom s v P) = zoom s (a*s*v) (variation j A P) := by
  have hx : (zoom s v P).divX = C (s*v)*Good.dilate s P.divX := by
    ext i
    rw [coeff_divX,zoom_coeff,coeff_C_mul,coeff_dilate,coeff_divX,pow_succ]
    ring
  rw [variation,hx]
  simp only [zoom,variation,derivative_C_mul,derivative_dilate,map_sub,map_add,map_mul,
    map_ofNat,map_natCast]
  ring

theorem Lower.zoomed (h : Lower q A D P T F) {s a c v : K}
    (hs : s ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hv : v ≠ 0) :
    Lower q (zoom s a A) (zoom s c D) (zoom s v P)
      (zoom s (a*(s*v)^2) T) (zoom s (c*(s*v)^2) F) := by
  have hn : ∀ (b : K) (U : K[X]), b ≠ 0 → U ≠ 0 → zoom s b U ≠ 0 := by
    intro b U hb hu hh
    have he := congrArg (fun V => coeff V U.natDegree) hh
    rw [zoom_coeff,coeff_natDegree,coeff_zero] at he
    exact mul_ne_zero hb (mul_ne_zero (leadingCoeff_ne_zero.mpr hu)
      (pow_ne_zero _ hs)) he
  refine ⟨(zoom_degree ..).trans h.dp,(zoom_degree ..).trans h.dt,
    (zoom_degree ..).trans h.df,by rw [zoom_coeff,h.t₀,zero_mul,mul_zero],?_,?_,?_⟩
  · have hz := pow_ne_zero 2 (mul_ne_zero hs hv)
    exact h.nonzero.imp (hn _ _ hv) (Or.imp (hn _ _ (mul_ne_zero ha hz))
      (hn _ _ (mul_ne_zero hc hz)))
  · rw [zoom_variation]
    convert (zoom_degree s ((a*s*v)^2) _).trans h.short using 2
    simp only [zoom,delta,map_sub,map_mul,map_ofNat,map_pow]
    ring
  · rw [zoom_variation,zoom_variation]
    convert (zoom_degree s (a*c*s^3*v^2) _).trans h.equation using 2
    simp only [zoom,secondRow,derivative_C_mul,derivative_dilate]
    simp only [map_sub,map_add,map_mul,map_ofNat,map_pow]
    ring

theorem Lower.rescale (h : Lower q A D P T F) {v : K} (hv : v ≠ 0) :
    Lower q A D (C v*P) (C (v^2)*T) (C (v^2)*F) := by
  have one (U : K[X]) : Good.dilate 1 U = U := by
    ext i
    rw [coeff_dilate,one_pow,mul_one]
  simpa only [zoom,one,map_one,one_mul] using
    h.zoomed (one_ne_zero (α := K)) one_ne_zero one_ne_zero hv

end J2.ThreeEightyFour.Atlas

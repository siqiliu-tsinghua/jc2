module

public import J2.Check.Horner

/-! # Uniqueness of a lift at a simple reduced polynomial root -/

@[expose] public section
noncomputable section
namespace J2.Check.Horner

open Good IsLocalRing

variable {K L : Type*} [CommRing K] [CommRing L]

/-- Divided difference, well defined also on the diagonal. -/
def secant (x y : K) : List ℤ → K
  | [] => 0
  | _::l => val y l+x*secant x y l

theorem secant_mul (x y : K) (l : List ℤ) :
    (x-y)*secant x y l = val x l-val y l := by
  induction l with
  | nil => simp [secant,val]
  | cons a l ih =>
    rw [secant,val,val]
    linear_combination x*ih

theorem secant_map (φ : K →+* L) (x y : K) (l : List ℤ) :
    φ (secant x y l) = secant (φ x) (φ y) l := by
  induction l with
  | nil => simp [secant]
  | cons a l ih => rw [secant,map_add,map_val,map_mul,ih,secant]

theorem lift_unique {F : Type*} [Field F] {A : ValuationSubring F}
    {x y : F} {b : ResidueField A} {l : List ℤ}
    (hx : Red A x b) (hy : Red A y b) (fx : val x l = 0) (fy : val y l = 0)
    (hb : secant b b l ≠ 0) : x = y := by
  have hc : Red A (secant x y l) (secant b b l) := by
    obtain ⟨u,rfl,hu⟩ := hx
    obtain ⟨v,rfl,hv⟩ := hy
    refine ⟨secant u v l,secant_map A.subtype _ _ _,?_⟩
    rw [secant_map,hu,hv]
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (x-y)*secant x y l = 0 by rw [secant_mul,fx,fy,sub_zero])).resolve_right
    (hc.ne hb)

end J2.Check.Horner

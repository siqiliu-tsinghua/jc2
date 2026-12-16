module

public import J2.MixedRows.Dichotomy

/-! # Pairing the two signs of the first amplitude -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Check

variable {K : Type*} [Field K] {T : Board K}

def Negative (T : Board K) :=
  value (values T) 8093 = Check.eval (values T) [(1,91),(7853,43),(7873,24),(484291439477,39)]

theorem negative_iff (T : Board K) :
    Negative T ↔ T 8 3 3 = 91 + (43*T 8 1 1 + (24*T 8 1 3 + 39*(T 8 1 1)^3)) := by
  have h₁ : value (values T) 8093 = T 8 3 3 :=
    access T (r := 8) (k := 3) (m := 3) (by decide) (by decide)
  have h₂ : value (values T) 7873 = T 8 1 3 :=
    access T (r := 8) (k := 1) (m := 3) (by decide) (by decide)
  have h₃ : value (values T) 484291439477 = (T 8 1 1)^3 := by
    rw [show 484291439477 = 7853^3 by decide,value_pow,read_first]
  simp only [Negative,Check.eval,h₁,h₂,h₃,value_one,read_first,Int.cast_ofNat,mul_one,add_zero]

theorem Scaled.reflect (h : Scaled T) : Scaled (stretch 1 1 (-1) T) := by
  simp only [Scaled,Check.eval,read_first_sq,read_second,read_other,by_order,value_one] at *
  simpa using h

/-- Changing the sign of the uniformizer leaves the scale fixed and reverses
    the two odd amplitudes. Only two of the four sign choices need elimination. -/
theorem reflection [CharP K 103] (h : Reduced T) (hs : Scaled T)
    (hneg : ∀ V : Board K, Reduced V → Scaled V → Negative V) : False := by
  have h₁ := (negative_iff _).mp (hneg T h hs)
  have h₂ := (negative_iff _).mp (hneg _ (h.rescale (neg_ne_zero.mpr one_ne_zero)) hs.reflect)
  simp only [by_order] at h₂
  have hz : (182 : K) ≠ 0 := by simpa using nz (K := K) (n := 182) (by decide)
  apply hz
  linear_combination -h₁ - h₂

end J2.MixedRows

module

public import J2.MixedRows.Rescale

/-! # Converting the two factors into the two finite calculations -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Check

variable {K : Type*} [Field K] {T : Board K}

theorem read_first (T : Board K) : value (values T) 7853 = T 8 1 1 :=
  access T (r := 8) (k := 1) (m := 1) (by decide) (by decide)

theorem read_first_sq (T : Board K) : value (values T) 61669609 = (T 8 1 1)^2 := by
  rw [show 61669609 = 7853^2 by decide,value_pow,read_first]

theorem read_second (T : Board K) : value (values T) 7951 = T 8 2 2 :=
  access T (r := 8) (k := 2) (m := 2) (by decide) (by decide)

theorem read_other (T : Board K) : value (values T) 7867 = T 8 1 2 :=
  access T (r := 8) (k := 1) (m := 2) (by decide) (by decide)

def FirstFactor (T : Board K) := value (values T) 7867 =
  Check.eval (values T) [(7951,12),(61669609,95)]

def SecondFactor (T : Board K) := value (values T) 7867 =
  Check.eval (values T) [(7951,96),(61669609,87)]

def Scaled (T : Board K) :=
  value (values T) 7951 = Check.eval (values T) [(1,35),(61669609,5)] ∧
  value (values T) 7867 = Check.eval (values T) [(1,64),(61669609,52)]

theorem split_cases [CharP K 103] [IsAlgClosed K] (h : Reduced T)
    (he : FirstFactor T ∨ SecondFactor T) :
    FirstFactor T ∨ ∃ V : Board K, Reduced V ∧ Scaled V := by
  by_cases ht : FirstFactor T
  · exact .inl ht
  have hr := he.resolve_left ht
  simp only [FirstFactor,SecondFactor,Check.eval,read_first_sq,read_second,
    read_other,Int.cast_ofNat,add_zero] at ht hr
  obtain ⟨V,hv,hb,hc⟩ := h.normalize ht hr
  refine Or.inr ⟨V,hv,?_⟩
  simp only [Scaled,Check.eval,read_first_sq,read_second,read_other,Int.cast_ofNat,add_zero,
    value_one,mul_one]
  exact ⟨hb,hc⟩

end J2.MixedRows

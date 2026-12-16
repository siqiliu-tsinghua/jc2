module

public import J2.MixedRows.System
public import J2.Good.Closed

/-! # Normalizing the second correction on the nondegenerate factor -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Fold

variable {K : Type*} [Field K] {T U V : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}

theorem Reduced.rescale (h : Reduced T) (ht : t ≠ 0) : Reduced (stretch 1 1 t T) := by
  refine ⟨h.toRows.stretch 1 t one_ne_zero,?_,?_⟩
  · intro r k
    rw [by_order,pow_zero,mul_one,h.corner]
  obtain ⟨r,k,m,hm,hl,hn⟩ := h.alive
  exact ⟨r,k,m,hm,hl,by rw [by_order]; exact mul_ne_zero hn (pow_ne_zero m ht)⟩

theorem Reduced.normalize [CharP K 103] [IsAlgClosed K] (h : Reduced T)
    (hn : T 8 1 2 ≠ 12*T 8 2 2+95*(T 8 1 1)^2)
    (he : T 8 1 2 = 96*T 8 2 2+87*(T 8 1 1)^2) :
    ∃ V : Board K, Reduced V ∧ V 8 2 2 = 35+5*(V 8 1 1)^2 ∧
      V 8 1 2 = 64+52*(V 8 1 1)^2 := by
  have hz : (103 : K) = 0 := (CharP.cast_eq_zero_iff K 103 103).mpr dvd_rfl
  have hb : T 8 2 2-5*(T 8 1 1)^2 ≠ 0 := by
    intro hh
    apply hn
    linear_combination he + 84*hh + 4*(T 8 1 1)^2*hz
  have h₃ : (35 : K) ≠ 0 := by simpa using nz (K := K) (n := 35) (by decide)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (35/(T 8 2 2-5*(T 8 1 1)^2)) (by decide : 0 < 2)
  have ht' : t ≠ 0 := by
    intro h₀
    rw [h₀,zero_pow (by decide : 2 ≠ 0)] at ht
    exact div_ne_zero h₃ hb ht.symm
  have hc : t^2*(T 8 2 2-5*(T 8 1 1)^2) = 35 := by rw [ht,div_mul_cancel₀ _ hb]
  refine ⟨_,h.rescale ht',?_,?_⟩ <;> simp only [by_order,pow_one]
  · linear_combination hc
  linear_combination t^2*he+96*hc+(32+5*t^2*(T 8 1 1)^2)*hz

end J2.MixedRows

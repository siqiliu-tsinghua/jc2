module

public import J2.ThreeNinetyOne.RatioTests
public import J2.MomentOrder.Ceiling
public import J2.Residue.DoubleMoment

/-! # The sixth moment of Q over the sixth power of P -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Ratio
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {A B S f g : K[X]} {z a J v : K} {i j : ℕ}

namespace Point
variable (h : Point P Q R f z J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem reverse :
    Moment.Ratio (invert 4 108 (P^6)) (invert 4 117 Q) 360 390 2 := by
  have ht := h.table.source h.source (by decide) (E' := 60) rfl (F' := 390) rfl
  have hp : invert 4 108 (P^6) = (invert 4 18 P)^6 := h.table.first.reindex_pow 1 6
  have ho : Moment.Order (invert 4 18 P) (invert 4 117 Q) 60 390 2 := by
    obtain ⟨u,hu⟩ := ht
    rw [Moment.Order,hu]
    exact dvd_mul_left _ _
  rw [hp]
  simpa only [pow_one,mul_one,one_mul] using (ho.power 1).denominator (by decide : 0 < 6)

theorem exclude : False := by
  obtain ⟨S,hs⟩ := table (h.table.monic.pow 6) (by decide) (by decide)
    (level_pow h.table.first 6) h.table.second
  have ht : Residue.Table (P^6) Q S 108 117 4 := hs
  apply h.late
  refine MomentOrder.reverse_test ht (by decide) (by decide) h.reverse
    (E := 72) (F := 78) rfl rfl (by decide) (d := 6) ?_
    (((monic_X_sub_C z).pow 5).mul monic_X) (by decide) ?_
  · rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) X_ne_zero,
      natDegree_pow,natDegree_X_sub_C,natDegree_X]
  intro p hp i hi
  by_cases hl : p ≤ 3
  · refine ⟨(X-C z)^p*1,((monic_X_sub_C z).pow _).mul monic_one,?_,
      fun v hv => h.early (by omega) (by omega) (Or.inl (by omega)) (by omega) hv⟩
    simp [natDegree_pow]
  have ha : p = 4 ∨ p = 5 := by omega
  refine ⟨(X-C z)^(p-1)*X,((monic_X_sub_C z).pow _).mul monic_X,?_,
    fun v hv => h.early (by omega) (by omega) (Or.inr (dvd_refl _)) (by rcases ha with rfl|rfl <;> omega) hv⟩
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) X_ne_zero,
    natDegree_pow,natDegree_X_sub_C,natDegree_X]
  omega

end Point

theorem _root_.J2.ThreeNinetyOne.track7 (g : Routed P Q H z 2 13 21 9 21 9 3 1 6 2 7 ⟨21,3,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := input g
  exact h.exclude

end J2.ThreeNinetyOne.Ratio

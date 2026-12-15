module

public import J2.NineBranches.Transfer
public import J2.MomentOrder.Ceiling
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # Exclude the ninefold column by the first weighted test at order eighteen -/

@[expose] public section
noncomputable section
namespace J2.NineBranches
open Polynomial Poles Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f : K[X]} {i : ℕ}
variable {a b e : ℕ}

theorem only (h : Data 3 4 15 4 15 6 P Q R f J) (hz : f.rootMultiplicity 0 = 9)
    (hr : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 3)
    (hi : i ≤ 18) (ht : AtIndex P (G*Q) 45 320 i v) : Value P (G*Q) 27 320 i v := by
  obtain ⟨B,W,hw,he⟩ := ht
  have hb := hw.border_of_degree (by decide) (h.monic.pow 3) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have hh : (border B).rootMultiplicity 0 = 27 := by rw [hb,order_pow h.monic.ne_zero,hz]
  have hp := hw.select_power hh (by decide) (by decide) (by omega : i+2*(3*15) < 320)
    (h.source.multiple _) (by
      intro t ht _
      rw [hb,order_pow h.monic.ne_zero]
      have := hr t ht
      have hl := mul_le_mul_of_nonneg_right (show (↑(3*15:ℕ):ℤ)+i-↑(4*15:ℕ) ≤ 3 by omega)
        (Int.natCast_nonneg (3*f.rootMultiplicity t))
      constructor <;> omega)
  simpa only [center,map_zero,add_zero,subst_id,he] using hp

theorem column (h : Data 3 4 15 4 15 6 P Q R f J) (hz : f.rootMultiplicity 0 = 9)
    (hr : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 3) (hs : Opening P Q H a b e) : False := by
  apply hs.high
  apply only h hz hr le_rfl
  rw [← vertical_X]
  refine MomentOrder.top_test h.table (by decide) (by decide) h.source (by decide)
    (E' := 225) rfl (F' := 300) rfl (by decide) natDegree_X monic_X (by decide) ?_
  intro p hp j hj
  have he : p = 0 := by omega
  subst p
  refine ⟨1,monic_one,natDegree_one,fun v hv => hs.low (by omega : j ≤ 16) ?_⟩
  simpa using only h hz hr (by omega : j ≤ 18) hv

theorem impossible (h : Branch P Q H z 75 3 4 60 15 5 1 15 4 9) : False := by
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨hz,hr⟩ := h.single_orbit (l := 3) (by decide) (by decide +kernel)
  obtain ⟨w,H,a,b,e,ho⟩ := opening (g.chart hz (by decide))
  refine column ((g.translate (z^5)).shear (by decide : 0 < 1) (by decide) w) ?_ ?_ ho
  · rw [order_comp g.monic.ne_zero (by simp only [derivative_add,derivative_X,derivative_C,add_zero,eval_one,ne_eq,one_ne_zero,not_false_eq_true]),eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp g.monic.ne_zero (by simp only [derivative_add,derivative_X,derivative_C,add_zero,eval_one,ne_eq,one_ne_zero,not_false_eq_true]),eval_add,eval_X,eval_C]
  exact hr _ (by simpa)

end J2.NineBranches

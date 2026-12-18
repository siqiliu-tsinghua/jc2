module

public import J2.Split360.Nine.Change
public import J2.Split360.Nine.Budget

/-! # The two factors of the global derivative resultant -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

open Pivot Pivot.Point
variable {K E : Type*} [Field K] [Field E] {P Q U V : Plane K} {a b z J : K}
    {f g : K[X]} {m n i j k l : ℕ} {h : Point K E}
variable {T : Plane K} {u v : K}

theorem incoming (h : Point K E) (hf : f ≠ 0) (z : K) :
    h.ν (f.eval₂ h.ι (h.e^6+h.ι z)) = h.r^(6*f.rootMultiplicity z) := by
  have hx := h.incoming (by decide : 0 < 6) (show f.comp (X+C z) ≠ 0 from mt comp_X_add_C_eq_zero_iff.mp hf)
  rwa [eval₂_comp,eval₂_add,eval₂_X,eval₂_C,← row_order_zero,order_comp hf (by simp),
    eval_add,eval_X,eval_C,zero_add] at hx

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed E]

theorem local_order (h : Point K E) (ht : Board P Q T b u v J)
    (hz : (row T).rootMultiplicity z=30) :
    marker P Q ≠ 0 ∧ (marker P Q).rootMultiplicity z=5375 := by
  obtain ⟨U,a,ha⟩ := site12 ht.horizontal ht.centered hz
  have hp := ht.horizontal.minimal.horizontal ht.horizontal.left
  have hq := ht.horizontal.minimal.horizontal_right ht.horizontal.right
  have hn := ht.horizontal.top_orders
  have hx := incoming h hn.1 z
  rw [hn.2.2,hz] at hx
  have hy : (slice P 36).eval₂ h.ι (h.e^6+h.ι z) ≠ 0 := by
    apply (_root_.map_ne_zero h.ν).mp
    exact hx.trans_ne (pow_ne_zero _ h.rp.ne')
  have hc := finite_product h ha.toBranch (hp.bound.translateX_y z)
    (by rwa [slice_translateX,eval₂_comp,eval₂_add,eval₂_X,eval₂_C])
  have hv := marker_value h _ hp.bound hq.bound hy
  have hh : h.cross (h.e^6+h.ι z) P Q=h.r^390 := by
    simpa only [Point.cross,crit,translated] using hc
  rw [hx,hh,← pow_mul,← pow_add] at hv
  have hm : marker P Q ≠ 0 := by
    intro he
    rw [he,eval₂_zero,map_zero] at hv
    exact pow_ne_zero _ h.rp.ne' hv.symm
  rw [incoming h hm] at hv
  have h₁ := (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mp hv.le
  have h₂ := (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mp hv.ge
  exact ⟨hm,by omega⟩

theorem marker_degree (h : Point K E) (ht : Board P Q T b u v J) :
    marker P Q ≠ 0 ∧ (marker P Q).natDegree=10750 := by
  have hs := ht.horizontal
  have hz := hs.order_zero ht.centered
  obtain ⟨hm,h₀⟩ := local_order h ht hz
  have h₁ := (local_order h ht ht.second).2
  have hv : (marker P Q).roots.toFinset=({0,b}:Finset K) := by
    ext z
    rw [GD.root_mem hm,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ha
      by_contra! he
      have hd := three_orders hs.ne he.1 he.2 ht.left.symm
      rw [hz,ht.second,hs.degree] at hd
      have hn := hs.top_orders
      have hu : ¬(slice P 36).IsRoot z := mt ((rootMultiplicity_pos hn.1).mpr)
        (by rw [hn.2.2];omega)
      exact marker_regular z hs.minimal.keller (hs.minimal.horizontal hs.left).bound
        (hs.minimal.horizontal_right hs.right).bound hu ((rootMultiplicity_pos hm).mp ha)
    rintro (rfl|rfl) <;> omega
  refine ⟨hm,?_⟩
  rw [← count_all,hv,Finset.sum_pair ht.left.symm,h₀,h₁]

end J2.Split360.Nine

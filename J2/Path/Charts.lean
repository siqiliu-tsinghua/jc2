module

public import J2.Path.Positive

/-! # Local charts at the nonzero points of any positive side -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.PositiveSide
open Opposite

variable {K : Type*} [Field K] [CharZero K] {P Q H : Plane K}
  {r s g M B p q u v l D c k i : ℕ} {a : K} {L κ : Polynomial K}

theorem chart (h : PositiveSide P Q H r s g M B p q u v l D c)
    {b : Fin 2} (hn : profile b H ≠ 0)
    (ha : (profile b H).rootMultiplicity a = k) (hk : D < c*k) :
    Chart (centerFace (mixed u v) (↑(r*D:ℕ)) b a P)
      (centerFace (mixed u v) (↑(s*D:ℕ)) b a Q) r s D c k := by
  obtain ⟨_,_,hα,hβ,hf,hg⟩ := h.powers
  refine ⟨h.degrees.one_lt,h.degrees.lt,h.degrees.coprime,h.dp,hk,h.strict.le,
    starts_reindex h.first.bound hα hf hn ha,starts_reindex h.second.bound hβ hg hn ha,?_⟩
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have he : (↑(r*D:ℕ)+↑(s*D:ℕ)-((u:ℤ)-v)).toNat = (r+s)*D-c := by
    rw [Nat.add_mul,h.source]
    have := h.slope
    omega
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · have hh := initial_source h.first.bound h.second.bound hj
    rw [he] at hh
    exact ⟨_,mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h.up.ne')) hJ,
      centerFace_source hh a⟩
  · have hh := column_source h.first.bound h.second.bound hj
    rw [he] at hh
    exact ⟨_,mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h.vp.ne')) hJ,
      centerFace_source hh a⟩

variable [IsAlgClosed K]

theorem column_orders (h : PositiveSide P Q H r s g M B p q u v l D c)
    (ho : GD.Positions c D u ((M-B)/D) p (row H) L κ) (hi : i ∈ masses L) :
    ∃ a : K, (col H).rootMultiplicity a = i := by
  obtain ⟨x,hx,h₁⟩ := ho.orders h.row_ne hi
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq x h.vp'
  have hn : w ≠ 0 := fun hz => hx (by rw [← hw,hz,zero_pow h.vp'.ne'])
  have hv : (row H).comp (X^v) ≠ 0 := by
    rw [← expand_eq_comp_X_pow]
    exact (expand_ne_zero h.vp').mpr h.row_ne
  refine ⟨w^u,?_⟩
  rw [← order_comp_pow h.col_ne hn h.up',mixed_projections h.homogeneous,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero D X_ne_zero) hv),
    rootMultiplicity_eq_zero (by rw [IsRoot,eval_X_pow]; exact pow_ne_zero _ hn),
    zero_add,order_comp_pow h.row_ne hn h.vp',hw,h₁]

theorem admits (h : PositiveSide P Q H r s g M B p q u v l D c)
    (ho : GD.Positions c D u ((M-B)/D) p (row H) L κ)
    (hi : i ∈ masses L) :
    (Sieve.Edge.mk M B u v D c 0).admits r s (masses L) i = true := by
  obtain ⟨_,hs⟩ := h.clock
  obtain ⟨a,_,ha⟩ := ho.orders h.row_ne hi
  have hn := hs.no_resonance a
  rw [ha] at hn
  simp only [Sieve.Edge.admits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases hn.lt_or_gt with hl|hl
  · exact Or.inl hl
  refine Or.inr ⟨hl,?_⟩
  have ht := h.chart (b := 0) h.row_ne ha hl
  obtain ⟨_,_,hp,_,he,_⟩ := h.powers
  by_cases hx : D.Coprime (GD.common M (masses L))
  · left
    apply ht.rigid_test h.strict
    rw [centerFace,border_subst,h.first.bound.border_reindex,profile_zero,he,map_mul,map_pow,
      row_C,map_add,border_y,border_C,mul_comp,C_comp,pow_comp]
    apply GD.rigid h.row_ne h.row_degree (h.bp.trans h.above) h.degrees.left_pos h.dp _ hx hp
    intro i hi
    obtain ⟨x,_,hh⟩ := ho.orders h.row_ne hi
    exact ⟨x,hh⟩
  by_cases hy : D.Coprime (GD.common B (masses L))
  · left
    obtain ⟨z,hz⟩ := h.column_orders ho hi
    apply (h.chart (b := 1) h.col_ne hz hl).rigid_test h.strict
    rw [centerFace_border h.first.bound he]
    exact GD.rigid h.col_ne h.col_degree h.bp h.degrees.left_pos h.dp
      (fun _ => h.column_orders ho) hy hp z
  exact .inr ⟨⟨hx,hy⟩,ht.gridTree (grid_one _) (grid_one _) le_rfl⟩

theorem good (h : PositiveSide P Q H r s g M B p q u v l D c)
    (ho : GD.Positions c D u ((M-B)/D) p (row H) L κ) :
    Cluster.good r s D c p (masses L) = true := by
  obtain ⟨_,hs⟩ := h.clock
  obtain ⟨_,_,ha,_,he,_⟩ := h.powers
  exact Cluster.all (Q := Q) (T := (↑(s*D:ℕ))) h.degrees.left_pos ho hs h.first.bound
    ha he (fun _ _ _ hi hh => h.chart (b := 0) h.row_ne hi hh)

end J2.PositiveSide

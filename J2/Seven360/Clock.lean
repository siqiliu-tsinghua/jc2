module

public import J2.Seven360.Proper

/-! # Removing the simple zeros from the clock -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

omit [CharZero K] [IsAlgClosed K] in
theorem Sites.width (h : Sites b P Q f J s M) : 7*s.card+M.natDegree = b := by
  have hd := h.degree
  rw [h.factor,natDegree_mul ((nodes_monic s).pow _).ne_zero h.top.ne_zero,natDegree_pow,
    nodes_degree] at hd
  exact hd

theorem Sites.reduced (h : Sites b P Q f J s M) (hs : 1 < s.card) :
    ∃ G : K[X], 4*(s.card+M.natDegree+G.natDegree) = 3*b ∧
      17*derivative (nodes s)*M*G-nodes s*derivative M*G-4*nodes s*M*derivative G = 1 := by
  have hm := nodes_monic s
  obtain ⟨U,hu⟩ := h.clock
  have hn := mul_ne_zero hm.ne_zero h.top.ne_zero
  have hz : nodes s*M ∣ f := by
    rw [h.factor]
    exact mul_dvd_mul (dvd_pow_self _ (by decide : 7 ≠ 0)) (dvd_refl _)
  have hd : nodes s*M ∣ U := by
    apply GD.dvd_of_orders hn
    intro z
    by_cases ht : (nodes s*M).IsRoot z
    · have ha := (rootMultiplicity_pos hu.nonzero).mpr
        (hu.at_root (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ht).trans hz))).1
      suffices (nodes s*M).rootMultiplicity z ≤ 1 from this.trans ha
      by_cases hh : z ∈ s
      · rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero (h.unit _ hh),add_zero,
          nodes_order,ite_eq_left hh]
      exact ((le_rootMultiplicity_iff hu.nz).mpr
        ((pow_rootMultiplicity_dvd ..).trans hz)).trans (h.light z hh)
    rw [rootMultiplicity_eq_zero ht]
    omega
  obtain ⟨G,hG⟩ := hd
  have ht : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hu.nonzero)
  have hh := natDegree_mul hn ht
  rw [← hG,natDegree_mul hm.ne_zero h.top.ne_zero,nodes_degree] at hh
  refine ⟨G,?_,?_⟩
  · have he := hu.degree (by rw [h.degree]; exact h.size) (by omega)
    rw [h.degree,hh] at he
    omega
  have he := hu.eqn
  rw [hG,h.factor,map_one,derivative_mul,derivative_pow,derivative_mul,derivative_mul,map_natCast] at he
  apply mul_left_cancel₀ hu.nz
  rw [h.factor]
  norm_num at he
  linear_combination he

end J2.Seven360

module

public import J2.Seven348.Cleared.End

/-! # The degree twelve clock for three sevenfold sites -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Cleared
open Polynomial Poles Residue
open scoped Classical

open TwoTwentyEight (Site weight_dvd)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R Z : Plane K}
    {f M B D E : K[X]} {J z r ε : K} {s : Finset K} {i j k n : ℕ}

theorem reduced (h : Triple P Q R f J r) (g : Rows f r J M B D E) :
    ∃ G : K[X], G.natDegree = 12 ∧
      17*derivative (base r)*M*G-base r*derivative M*G-4*base r*M*derivative G = 1 := by
  obtain ⟨hc,hs⟩ := roots h
  have hm : (base r).Monic := hs ▸ nodes_monic {r,1,0}
  have hb : (base r).natDegree = 3 := by rw [← hs,nodes_degree,hc]
  obtain ⟨U,hu⟩ := h.clock
  have hn := mul_ne_zero hm.ne_zero g.monic.ne_zero
  have hz : base r*M ∣ f := by
    rw [g.factor]
    exact mul_dvd_mul (dvd_pow_self _ (by decide : 7 ≠ 0)) (dvd_refl _)
  have hd : base r*M ∣ U := by
    apply GD.dvd_of_orders hn
    intro z
    by_cases ht : (base r*M).IsRoot z
    · have ha := (rootMultiplicity_pos hu.nonzero).mpr
        (hu.at_root (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ht).trans hz))).1
      suffices (base r*M).rootMultiplicity z ≤ 1 from this.trans ha
      by_cases hh : z ∈ ({r,1,0} : Finset K)
      · have he : (base r).eval z = 0 := by rw [← hs,nodes_split hh]; simp
        rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero (g.read z he).unit,add_zero,
          ← hs,nodes_order,ite_eq_left hh]
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hh
      exact ((le_rootMultiplicity_iff hu.nz).mpr
        ((pow_rootMultiplicity_dvd ..).trans hz)).trans (h.simple z hh.2.2 hh.2.1 hh.1)
    rw [rootMultiplicity_eq_zero ht]
    omega
  obtain ⟨G,hG⟩ := hd
  have ht : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hu.nonzero)
  have hh := natDegree_mul hn ht
  rw [← hG,natDegree_mul hm.ne_zero g.monic.ne_zero,hb,g.degree] at hh
  refine ⟨G,?_,?_⟩
  · have he := hu.degree (by rw [h.degree]; decide) (by omega)
    rw [h.degree,hh] at he
    omega
  have he := hu.eqn
  rw [hG,g.factor,map_one,derivative_mul,derivative_pow,derivative_mul,derivative_mul,map_natCast] at he
  apply mul_left_cancel₀ hu.nz
  rw [g.factor]
  norm_num at he
  linear_combination he

end J2.Seven348.Cleared

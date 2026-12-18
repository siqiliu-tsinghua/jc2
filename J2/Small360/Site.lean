module

public import J2.Small360.Setup

/-! # Lifting a fivefold split with all source and leading constants retained -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q R U V H W T : Plane K} {z J t u w : K} {f L g : K[X]}
    {D c B v a b k m n i j : ℕ}

abbrev sectionPoly (H : Plane K) := GD.unitLeading (col H)

theorem scale_child (hm : g.Monic) (hd : g.natDegree = 5) {x : K}
    (he : border P = C x*g^n) (hh : (border P).coeff (n*5) = u^n) :
    border P = (C u*g)^n := by
  have hw : (g^n).natDegree = n*5 := by rw [natDegree_pow,hd]
  rw [he,coeff_C_mul,← hw,coeff_natDegree,(hm.pow n).leadingCoeff,mul_one] at hh
  rw [he,hh,mul_pow,map_pow]

namespace ClusterAt
variable (h : ClusterAt P Q D c a v z U V H) (e : Setup D c B a v)
include h

theorem zero (hz : z = 0) : (sectionPoly H).rootMultiplicity 0 = 1 :=
  (GD.unit_order (h.shape.col_ne h.tie.bp) 0).trans (h.start hz)

theorem equation (e : Setup D c B a v) (p : Face 2 3 D c B P Q f J) :
    localJac (↑(2*(5*v):ℕ)) (↑(3*(5*v):ℕ)) (focus a 1 10 U) (focus a 1 15 V) =
      MvPolynomial.C J*x K^((2+3)*(5*v)-4*v) := by
  have k := e.cut
  have he := inward_source h.tie.first h.tie.second (h.path.keep (p.centered z))
  have hh : -((a:ℤ)*(2*5:ℕ)) + -((a:ℤ)*(3*5:ℕ)) + a +
      (1:ℕ) * ↑((2+3)*D-c : ℕ) = (↑((2+3)*(5*v)-4*v : ℕ):ℤ) := by
    have hd := k.diff p.bound
    rw [inward_zero,inward_one] at hd
    rw [Nat.cast_sub k.bound]
    linear_combination -hd
  rw [k.external,k.external,hh,Int.toNat_natCast,Nat.cast_one,Int.cast_one,one_mul] at he
  exact he

variable [CharZero K] [IsAlgClosed K]
include e

theorem orders :
    (∀ t : K, (sectionPoly H).rootMultiplicity t ≤ 3) ∧
    ∃ t : K, 2 ≤ (sectionPoly H).rootMultiplicity t := by
  have hv := e.index
  obtain ⟨L,ho,hl⟩ := Cluster.split h.chart h.chart.parent_index (grid_one _) (grid_one _)
    h.tie e.cut (by omega) h.shape h.proper
  obtain ⟨hs,⟨i,hi,hj⟩⟩ := e.physical hl
  have hn := h.shape.col_ne h.tie.bp
  constructor
  · intro t
    rw [sectionPoly,GD.unit_order hn]
    by_cases hx : (col H).rootMultiplicity t = 0
    · omega
    exact hs _ (TwoForty.First.member hn ho t (by omega))
  rcases List.mem_cons.mp hi with h₀|h₀
  · exact ⟨0,by rw [sectionPoly,GD.unit_order hn,← h₀]; exact hj⟩
  obtain ⟨t,_,ht⟩ := Cluster.realize hn ho h₀
  exact ⟨t,by rw [sectionPoly,GD.unit_order hn,ht]; exact hj⟩

omit [IsAlgClosed K] in
theorem clock : ∃ S, Clock (4*v) (5*v) (sectionPoly H) S 1 := by
  obtain ⟨T,hT,_⟩ := h.chart.clock h.tie e.cut h.shape
  exact clock_unit (GD.unit_clock hT)

theorem child (p : Face 2 3 D c B P Q f J) (hz : f.rootMultiplicity z = 5) :
    Child (focus a 1 10 U) (focus a 1 15 V) (sectionPoly H) (amplitude f 5 z) J v := by
  obtain ⟨F,hf,hF⟩ := order_factor p.monic.ne_zero z
  rw [hz] at hf
  obtain ⟨hm,hd,⟨_,_,hx⟩,⟨_,_,hy⟩⟩ := h.shape.normalized h.tie
  obtain ⟨ht,hu⟩ := h.orders e
  refine ⟨e.index,by rw [amplitude_factor hf];exact hF,hm,hd,ht,hu,?_,?_,p.jn,h.equation e p⟩
  · exact scale_child hm hd hx (by
      rw [amplitude_factor hf]
      exact (h.tie.first.initial_top h.tie.bp).trans (h.path.border_eq.1 ▸
        centered_top p.first hf))
  · exact scale_child hm hd hy (by
      rw [amplitude_factor hf]
      exact (h.tie.second.initial_top h.tie.bp).trans (h.path.border_eq.2 ▸
        centered_top p.second hf))

end ClusterAt

end J2.Small360

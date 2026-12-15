module

public import J2.OuterFour.Jet
public import J2.SevenPairs.Interpolation
public import J2.GD.Positive.Orbit
public import J2.Pivot.Chart
public import J2.GD.Flux.Transport

/-! # The common first lift on both branches containing a nonzero fourfold root -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V W : Plane K} {J a b w z c d : K}
    {p q e g N A B F L : K[X]} {m n k i j : ℕ}

open GD Approx Opposite SevenPairs

structure Split (g L : K[X]) (j : ℕ) : Prop extends Orbits g L 2 j where
  shape : j = 0 ∧ masses L = [4,1,1,1] ∨ j = 4 ∧ masses L = [4,1]

namespace Split
variable (h : Split g L j)
include h

omit [IsAlgClosed K] in
theorem cases (hz : 0 < g.rootMultiplicity z) : g.rootMultiplicity z = 1 ∨
    g.rootMultiplicity z = 4 := by
  by_cases hn : z = 0
  · rw [hn,h.order_zero] at hz ⊢
    have := h.shape
    omega
  rw [h.order hn] at hz ⊢
  have hh := (masses_mem L).mpr ⟨_,(GD.root_mem h.ne).mpr hz,rfl⟩
  rcases h.shape with ⟨_,hm⟩|⟨_,hm⟩ <;> simp [hm] at hh <;> tauto

theorem root (hn : n = 1 ∨ n = 4) : ∃ z : K, z ≠ 0 ∧ g.rootMultiplicity z = n := by
  classical
  have hh : n ∈ masses L := by
    rcases h.shape with ⟨_,hm⟩|⟨_,hm⟩ <;> simp [hm] <;> tauto
  obtain ⟨w,hw,he⟩ := (masses_mem L).mp hh
  have hf : w ≠ 0 := by
    intro hz
    rw [hz] at hw
    exact h.nz ((mem_roots h.ne).mp (Multiset.mem_toFinset.mp hw))
  simpa only [he] using h.realize w hf

theorem cube (s : Stage P Q a g) :
    ∃ T, border T = stem a g ∧ x K^2 ∣ lower P-T^3 := by
  apply lift_free (by decide) s.first
  intro i E hi hr
  apply GD.dvd_of_orders (pow_ne_zero _ s.sn)
  intro z
  rw [order_pow s.sn,s.ord]
  by_cases hz : 0 < g.rootMultiplicity z
  · rcases h.cases hz with hm|hm
    · obtain ⟨V,hv⟩ := TwoHundred.satellite (s.child z 1 hm (by decide))
      have := hv.order hr (by decide) (by decide) (by decide)
      omega
    · have hc := s.child z 4 hm (by decide)
      have hv : PowerContact 3 (lower P) z (3*4) 1 3 (center z (lower P)) :=
        ⟨hc.first,(TwoHundred.central_tie hc).first,fun h' => h'.at_center _⟩
      have := hv.order hr (by decide) (by decide) (by decide)
      omega
  omega

theorem source (s : Stage P Q a g) :
    ∃ J : K, J ≠ 0 ∧ localJac 6 8 (lower P) (upper Q) = MvPolynomial.C J*x K^9 ∧
      x K^2 ∣ upper Q^3-lower P^4 := by
  obtain ⟨J,hn,hj⟩ := s.equation
  obtain ⟨z,_,hz⟩ := h.root (n := 1) (.inl rfl)
  refine ⟨J,hn,hj,window (z := z) s.first s.second ?_ ?_ hj⟩
  · rw [s.ord]; exact hz
  rw [s.sd]; decide

theorem jet (s : Stage P Q a g) (hz : g.rootMultiplicity z = 4)
    (ht : border T = stem a g) (hu : x K^2 ∣ lower P-T^3)
    (ha : (stem a g).comp (X+C z) = X^4*A) (hn : A.coeff 0 ≠ 0)
    (hb : (coeffX T 1).comp (X+C z) = X*B) :
    16*A.coeff 0*B.coeff 1 = 3*A.coeff 1*B.coeff 0 := by
  obtain ⟨J,hJ,hj,hd⟩ := h.source s
  have hc := s.child z 4 hz (by decide)
  apply slope hc (TwoHundred.central_tie hc) _ hJ (Pivot.centered_source hj z) _ hn
  · rw [coeffX_center,coeffX_eq hu (by decide),coeff_cube,ht,mul_comp,mul_comp,
      pow_comp,ha,hb]
    simp
  · simpa only [map_pow,map_sub,center,subst_x] using map_dvd (center z) hd
  · rw [border_center,s.first,pow_comp,ha]

end Split

end J2.OuterFour

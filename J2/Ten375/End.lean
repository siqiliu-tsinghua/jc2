module

public import J2.Ten375.Input

/-! # At most seven tests isolate the first quadratic or cubic contribution -/

@[expose] public section
noncomputable section
namespace J2.Ten375
open Polynomial Residue Poles
open scoped Classical

open Cluster MomentOrder
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

/-- Upper bound for the number of Taylor coefficients at a root of order k. -/
def width (i k : ℕ) : ℕ :=
  if k = 5 then if i < 30 then 0 else 1
  else if k = 10 then if i < 29 then 0 else if i < 31 then 1 else if i < 33 then 2 else 3
  else if k = 15 then min (i-28) 4 else 0

namespace Setup
variable (h : Setup P Q f L J)
include h

theorem budget (hi : i ≤ 33) :
    ∑ z ∈ f.roots.toFinset, width i (f.rootMultiplicity z) ≤ i-26 := by
  rw [h.orbit.sum (width i) (by simp [width]),h.orbit.order_zero,← Opposite.masses_sum L]
  rcases h.orders with hr|hr|hr <;> rw [hr] <;> simp [width] <;> (try split_ifs) <;> omega

theorem vanish (hi : i ≤ 33) (prev : ∀ j < i, Quiet P Q 512 j)
    (hz : z ∈ (border P).roots.toFinset) (hk : 0 < f.rootMultiplicity z)
    (hp : width i (f.rootMultiplicity z) ≤ p)
    (hv : Value (center z P) (y K^p*center z Q) ((border P).rootMultiplicity z) 512 i v) :
    v = 0 := by
  rcases h.mass hk with he|he|he
  · rw [h.ord he] at hv
    by_cases ht : i < 30
    · exact MomentOrder.light ((h.toFace.source.centered z).single) (by omega)
        (l := 10) (by decide) (by omega) (by decide) le_rfl hv
    simp [he,width,ht] at hp
    exact light_test (ratio_of_source h.toFace.source) hz (h.ord he) (by decide)
      (by decide) (by omega) (by omega) prev (by omega) hv
  · rw [h.ord he] at hv
    obtain ⟨U,V,H,path,g⟩ := opening (h.chart he (by decide))
    apply g.delay _ (h.shift_value he (by decide) prev path hv)
    simp [width,he] at hp
    split_ifs at hp <;> omega
  rw [h.ord he] at hv
  obtain ⟨U,V,H,path,g⟩ := triples (h.chart he (by decide))
  apply g.delay _ (h.shift_value he (by decide) prev path hv)
  simp [width,he] at hp
  omega

theorem quiet (hi : i ≤ 33) : Quiet P Q 512 i := by
  refine h.tests.quiet (by omega) ?_
  intro j hj prev
  have hs (z : K) (hz : z ∈ (border P).roots.toFinset) : 0 < f.rootMultiplicity z := by
    rw [h.first,GD.root_mem (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero] at hz
    omega
  refine ⟨fun z => width j (f.rootMultiplicity z),j-26,?_,by omega,?_⟩
  · exact (Finset.sum_le_sum_of_subset (fun z hz => (GD.root_mem h.monic.ne_zero).mpr
      (hs z hz))).trans (h.budget (by omega))
  exact fun z hz _ _ => h.vanish (by omega) prev hz (hs z hz)

end Setup

theorem exclude (g : Branch P Q H z 125 2 3 100 25 5 1 25 4 10) : False := by
  obtain ⟨P,Q,f,L,J,z,h,hz⟩ := input g (.inl rfl)
  have hv := (h.quiet (i := 33) le_rfl).at_order h.tests.monic (h.ord hz) (by decide) 2
  obtain ⟨U,V,H,path,t⟩ := opening (h.chart hz (by decide))
  exact t.nonzero (h.shift_value hz (by decide) (fun _ hj => h.quiet (by omega)) path hv)

theorem fifteen (g : Branch P Q H z 125 2 3 100 25 5 1 25 4 15) : False := by
  obtain ⟨P,Q,f,L,J,z,h,hz⟩ := input g (.inr rfl)
  have hv := (h.quiet (i := 32) (by decide)).at_order h.tests.monic (h.ord hz) (by decide) 3
  obtain ⟨U,V,H,path,t⟩ := triples (h.chart hz (by decide))
  exact t.nonzero (h.shift_value hz (by decide) (fun _ hj => h.quiet (by omega)) path hv)

end J2.Ten375

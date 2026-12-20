module

public import J2.Approx.Free
public import J2.Poles.Forced
public import J2.Poles.Face
public import J2.GD.Orders
public import J2.Opposite.Masses
public import J2.GD.Positive.Orbit

/-! # Lifting the cubic root through the first four layers of the fivefold cover -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles GD

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem simple (ho : Orbits f l 5 1) (hl : Opposite.masses l = [1,1,1])
    (z : K) (hz : 0 < f.rootMultiplicity z) : f.rootMultiplicity z = 1 := by
  by_cases he : z = 0
  · rw [he,ho.order_zero]
  rw [ho.order he] at hz ⊢
  simpa [hl] using (Opposite.masses_mem l).mpr ⟨_,(root_mem ho.ne).mpr hz,rfl⟩

theorem lift (h : Face 3 4 4 14 16 P Q f J)
    (hs : ∀ z : K, 0 < f.rootMultiplicity z → f.rootMultiplicity z = 1) :
    ∃ T U : Plane K, border T = f ∧ P = T^3+x K^5*U := by
  suffices ∃ T, border T = f ∧ x K^5 ∣ P-T^3 by
    obtain ⟨T,ht,U,he⟩ := this
    exact ⟨T,U,ht,by rw [← he]; ring⟩
  refine Approx.lift_free (by decide) h.first ?_
  intro i p hi hp
  refine dvd_of_orders (pow_ne_zero _ h.monic.ne_zero) fun z => ?_
  rw [order_pow h.monic.ne_zero]
  by_cases hz : 0 < f.rootMultiplicity z
  · have he := hs z hz
    obtain ⟨_,_,path,h',t⟩ := (h.chart he (by decide)).forced (a := 7) (b := 3)
      (by decide +kernel) (by decide) (by decide)
    have hh := hp.order (by decide) (by decide : 0 < 1) path h'.first t.first t.bp
    omega
  omega

end J2.Sixteen400

module

public import J2.Sixteen400.Signs

/-! # Three simple fivefold orbits cannot balance the weighted moment -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial GD Opposite Good IsLocalRing
open scoped Classical

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

variable {x e t r : K} {O : ValuationSubring K}

private theorem distinct [CharP (ResidueField O) 199] (ha : Red O (a/e) n)
    (hb : Red O (b/e) m) (hne : (n:ZMod 199) ≠ m) : a ≠ b := by
  rintro rfl
  apply hne
  apply ZMod.castHom_injective (ResidueField O)
  simpa only [map_natCast] using ha.unique hb

theorem impossible [CharZero K] [IsAlgClosed K] {g : K → K} (h : Clock 14 4 f W 1)
    (ho : Orbits f l 5 1) (hf : f.Monic) (hl : masses l = [1,1,1])
    (hw : Balance l g) : False := by
  obtain ⟨hm,hd,e,x,he,ha,hb,hc,hx⟩ := FiveSimple.positions h ho hf hl
  have hp := monic_form hm hd ha hb hc
  obtain ⟨O,hO,hx'⟩ := FiveRows.place hx
  obtain ⟨hb',hc'⟩ := FiveRows.coefficients hx'
  have get (n : ℕ) (hr : (n:ZMod 199)^3+40*n^2+13*n+115 = 0) :=
    locate hm hl he hp hx' hb' hc' hr
  obtain ⟨a₁,h₁,r₁⟩ := get (n := 63) (by decide +kernel)
  obtain ⟨a₂,h₂,r₂⟩ := get (n := 106) (by decide +kernel)
  obtain ⟨a₃,h₃,r₃⟩ := get (n := 189) (by decide +kernel)
  have h₁₂ := distinct r₁ r₂ (by decide)
  have h₁₃ := distinct r₁ r₃ (by decide)
  have h₂₃ := distinct r₂ r₃ (by decide)
  have hd' : l.roots.toFinset.card = 3 := by
    simpa [masses] using (show (masses l).length = 3 by rw [hl]; rfl)
  have hs : l.roots.toFinset = {a₁,a₂,a₃} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,h₁,h₂,h₃]
    rw [hd',Finset.card_insert_of_notMem (by simp [h₁₂,h₁₃]),
      Finset.card_insert_of_notMem (by simp [h₂₃]),Finset.card_singleton]
  have order (a : K) (ha : a ∈ l.roots.toFinset) : l.rootMultiplicity a = 1 := by
    simpa [hl] using (masses_mem l).mpr ⟨a,ha,rfl⟩
  have ht := hw.sum
  rw [hs,Finset.sum_insert (by simp [h₁₂,h₁₃]),Finset.sum_insert (by simp [h₂₃]),
    Finset.sum_singleton,← add_assoc] at ht
  exact no_signs ht
    (reduce_square (m := 140) hw (order _ h₁) he hp hx' hb' hc' r₁
      (by unfold valid; decide +kernel))
    (reduce_square (m := 144) hw (order _ h₂) he hp hx' hb' hc' r₂
      (by unfold valid; decide +kernel))
    (reduce_square (m := 40) hw (order _ h₃) he hp hx' hb' hc' r₃
      (by unfold valid; decide +kernel))

end J2.Sixteen400

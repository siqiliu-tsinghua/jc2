module

public import J2.TwoFortyFive.Local
public import J2.Poles.Cancel
public import J2.Poles.Gather

/-! # Only double roots contribute to the swapped third moment -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive
open Polynomial Residue GD.Double35

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : Polynomial K} {J : K} {xs : List K}

theorem collect (h : Input P Q R f J) (hz : f.rootMultiplicity 0 = 1)
    (hn : (0::xs).Nodup) (h₂ : ∀ z ∈ xs, f.rootMultiplicity z = 2)
    (hl : ∀ z, z ∉ xs → f.rootMultiplicity z ≤ 1) :
    ∃ w : K → K, (xs.map w).sum = 0 ∧ ∀ z ∈ xs, Law J (amplitude f 2 z) (w z) := by
  obtain ⟨S,hs⟩ := exchange h
  have hr := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by omega)
  obtain ⟨w,hw,hv⟩ := (hs.forward 240).gather h.second h.monic h.degree hr
    (by decide) (by decide : 30 < 240) hn (by intro z he; rw [h₂ z he]; decide)
    (by intro z ho he; rw [show f.rootMultiplicity z = 1 by have := hl z he; omega]; exact silent h z)
  refine ⟨w,hw.trans (vanish h hs),?_⟩
  intro z he
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [h₂ z he] at hg
  rw [amplitude_factor hg]
  apply local_value h (h₂ z he) hg
  simpa only [h₂ z he] using hv z he

theorem single {a : K} (h : Input P Q R f J) (hz : f.rootMultiplicity 0 = 1)
    (ha : f.rootMultiplicity a = 2) (hl : ∀ z, z ≠ a → f.rootMultiplicity z ≤ 1) : False := by
  have hn : 0 ≠ a := by rintro rfl; omega
  obtain ⟨w,hw,hu⟩ := collect h hz (xs := [a]) (by simp [hn]) (by simpa using ha)
    (by simpa using hl)
  exact (hu a (by simp)).ne h.jn (by simpa using hw)

end J2.TwoFortyFive

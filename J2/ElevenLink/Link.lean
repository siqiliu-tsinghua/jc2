module

public import J2.ElevenLink.Local
public import J2.Path.SideThird
public import J2.Residue.CrossingShift

/-! # Transferring the third residue through the two upper sides -/

@[expose] public section
noncomputable section
namespace J2.ElevenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R L : Plane K} {f g : Polynomial K} {z J w : K}
    {M B v u c i j l m n : ℕ}

theorem link_bounded {l' g b D d : ℕ} {A : Polynomial K} (h : Branch P Q H z g 3 4 M B 3 1 3 2 11)
    (s : PositiveSide P Q L 3 4 g m b M B u v l D c)
    (hd : 0 < d) (hu : u = v*3+d) (he : D = v*3+d*B)
    (hc : SideVanish K 3 4 D c l' (D+d)) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (hp : Top (axis 1) P (↑(3*b:ℕ))) (hr : Fraction P Q (3*b) A R)
    (hn : A*slice P (3*b) ≠ 0)
    (hmass : ∀ t : K, t ≠ 0 → (col L).rootMultiplicity t ≤ l') :
    slice R (3*b-1) ≠ 0 ∧
      (A*slice P (3*b)).rootMultiplicity 0 ≤ (slice R (3*b-1)).rootMultiplicity 0+3 := by
  exact s.third_order h hd hu he hc hl hB hb (q := 40) (by decide)
    (fun f _ _ t _ hi => early f hm t hi)
    (fun f hv ht => ramified f hm hv ht) hp hr hn hmass

/-- In both cases the inward step is one. The third residue is at
index 19 before crossing the side, independently of the ramification. -/
theorem link (h : Branch P Q H z 72 3 4 M B 3 1 3 2 11)
    (s : PositiveSide P Q L 3 4 72 54 18 M B u v 3 18 c)
    (hu : u = v*3+1) (he : 18 = v*3+B) (hc : c*3 ≤ 18)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (hp : Top (axis 1) P 54) (hr : Fraction P Q 54 g R)
    (hn : g*slice P 54 ≠ 0) :
    slice R 53 ≠ 0 ∧ (g*slice P 54).rootMultiplicity 0 ≤ (slice R 53).rootMultiplicity 0+3 := by
  have hB := hm.size
  have hv := s.vp'
  have h₁ : Top (axis 1) P (↑(3*18:ℕ)) := hp
  have h₂ : Fraction P Q (3*18) g R := hr
  have h₃ : g*slice P (3*18) ≠ 0 := hn
  have ht := link_bounded h s (d := 1) (by decide) hu (by omega)
    (l' := 3) (SideVanish.light hc) (by decide) (by omega) (by omega)
    hm h₁ h₂ h₃ (fun _ => s.col_order_le)
  exact ht

end J2.ElevenLink

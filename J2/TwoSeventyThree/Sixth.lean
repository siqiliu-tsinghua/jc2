module

public import J2.FiveQuad.Back
public import J2.Path.Apply

/-! # The single orbit of quadruple roots in degree 273 -/

@[expose] public section
noncomputable section
namespace J2.TwoSeventyThree
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R G : Plane K} {f : Polynomial K} {z J v : K} {i j l : ℕ}
open FiveQuad LightJet

theorem isolate {a b : K} {m : ℕ} (h : Data 2 3 13 8 26 3 P Q R f J)
    (s : Sites f z) (hp : Grid P 2 5 26) (hq : Grid Q 2 5 39) (hc : Clear f z P Q)
    (hg : Guard a b m m G) (hi : 26+i ≡ 13*(m+m)+39+13 [MOD 5])
    (hl : i < 26 ∨ i = 27 ∧ m = 11 ∧ Kills 13 (center 0 G))
    (hs : ∃ S, Piece P (G*Q) P S 52 128 ∧ entry S i 51 = 0) :
    Vanish P Q G z i := by
  obtain ⟨S,t,ht⟩ := hs
  have hu : Grid (G*Q) 2 5 ↑(13*(m+m)+39:ℕ) := by
    rw [Nat.cast_add]; exact hg.grid.mul hq
  refine Cover.orbit_zero (r := 2) (m := 26) t h.first h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [s.origin]; decide)) (by decide)
    (character (m := 26) hp) (character hu) (by decide) (a := 2) (by decide) hi
    (by decide) (by omega) s.nz (s.large z rfl) s.large ?_ ht
  intro w hw hw'
  rw [s.other w hw hw']
  rcases hl with hl|⟨rfl,rfl,hk⟩
  · rintro v ⟨_,_,hr,hb,he⟩
    by_contra hn
    have := hr.power_weight (by decide) hb (by omega : i+2*(2*13) < 128) (he.trans_ne hn)
      ((h.source.multiple G).centered w) (by decide)
    omega
  exact hc G hg.grid hk w hw hw'

theorem sixth (g : Routed P Q H z 2 3 65 26 65 26 13 5 13 8 4 ⟨65,13,[]⟩) : False := by
  obtain ⟨w,s⟩ := sites g.toBranch
  obtain ⟨_,_,_,_,t,hp,hq,_⟩ := DoubleTests.chart g.toBranch (γ := 18) rfl rfl
    (A := 2) (by decide) (τ := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (q := 2) rfl (by decide) rfl (by decide +kernel) s.origin
  obtain ⟨_,_,h,hp',hc⟩ := FiveQuad.choose t s hp hq
  obtain ⟨a,b,hb⟩ := back h s.origin hp'
  apply FiveQuad.exclude h.toFace (s.large w rfl) s.nz (a := a) (b := b)
  intro p q
  have h₁ := ten_guard w p q a b
  have h₂ := sixteen_guard w p q a b
  have h₃ := last_guard w p q a b
  exact ⟨isolate h s hp' hq hc h₁ (by decide) (.inl (by decide)) (hb h₁ rfl),
    isolate h s hp' hq hc h₂ (by decide) (.inl (by decide)) (hb h₂ rfl),
    isolate h s hp' hq hc h₃ (by decide) (.inr ⟨rfl,rfl,last_kills w p q a b⟩) (hb h₃ rfl)⟩

end J2.TwoSeventyThree

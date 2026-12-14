module

public import J2.FiveQuad.Parameter
public import J2.OneFifty.Endgame

/-! # Clearing every simple contribution with a common spectral parameter -/

@[expose] public section
noncomputable section
namespace J2.FiveQuad
open Polynomial Residue Poles LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R G U V T H : Plane K} {f A B : Polynomial K}
    {z a b t v J d : K} {m n i j k l N : ℕ} {w : K}

structure Sites (f : Polynomial K) (z : K) : Prop where
  origin : f.rootMultiplicity 0 = 1
  nz : z ≠ 0
  large : ∀ w, w^5 = z^5 → f.rootMultiplicity w = 4
  other : ∀ w, 0 < f.rootMultiplicity w → w^5 ≠ z^5 → f.rootMultiplicity w = 1
  single : ∀ w t, w ≠ 0 → t ≠ 0 → 0 < f.rootMultiplicity w → 0 < f.rootMultiplicity t →
    w^5 ≠ z^5 → t^5 ≠ z^5 → w^5 = t^5

theorem sites (h : Branch P Q H z 91 2 3 65 26 13 5 13 8 4) :
    ∃ t, Sites (GD.unitLeading (col H)) t := by
  obtain ⟨t,ht,hh,hl⟩ := Cover.orbit h
  obtain ⟨h₁,h₂⟩ := Cover.positive_zero h
  refine ⟨t,by omega,ht,hh,?_,?_⟩
  · intro w hw hn
    by_cases hv : w = 0
    · subst w; omega
    have := hl w hv hn
    omega
  intro a b ha hb ha' hb' h₃ h₄
  obtain ⟨L,_,ho,_⟩ := h.positions
  have hm := h.column_positions ho
  have hu := hh t rfl
  rw [hm.order ha] at ha'
  rw [hm.order hb] at hb'
  rw [hm.order ht] at hu
  have hd := hm.total
  rw [GD.unit_degree h.col_ne,h.col_degree] at hd
  by_contra hn
  have := three_orders hm.ne hn h₃ h₄
  omega

theorem simple_at (h : Data 2 3 13 8 26 3 P Q R f J) (hw : f.rootMultiplicity w = 1) :
    ∃ d : K, ∀ {G : Plane K} {e : K}, e = d ∨ Kills 13 (center w G) →
      Silent (spectral 26 e P) (G*Q) 2 1 128 27 w := by
  have hp : Starts (center w P) 2 := row_center_starts
    (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
    (by rw [h.first,order_pow h.monic.ne_zero,hw])
  have hq : Starts (center w Q) 3 := row_center_starts
    (by rw [h.second]; exact pow_ne_zero _ h.monic.ne_zero)
    (by rw [h.second,order_pow h.monic.ne_zero,hw])
  obtain ⟨d,hd⟩ := LightJet.simple hp hq (h.centered w) (by decide) (by decide)
    (N := 128) (by decide)
  refine ⟨d,?_⟩
  intro G e hg v hv
  rw [spectral_center,map_mul] at hv
  exact hd hg hv

def Clear (f : Polynomial K) (z : K) (P Q : Plane K) : Prop :=
  ∀ G, Grid G 2 5 286 → Kills 13 (center 0 G) →
    ∀ w, 0 < f.rootMultiplicity w → w^5 ≠ z^5 → Silent P (G*Q) 2 1 128 27 w

theorem choose (h : Data 2 3 13 8 26 3 P Q R f J) (s : Sites f z)
    (hp : Grid P 2 5 26) (hq : Grid Q 2 5 39) :
    ∃ U V, Data 2 3 13 8 26 3 U Q V f J ∧ Grid U 2 5 26 ∧ Clear f z U Q := by
  suffices ∃ d : K, ∀ G, Grid G 2 5 286 →
      ∀ w, w ≠ 0 → 0 < f.rootMultiplicity w → w^5 ≠ z^5 →
        Silent (spectral 26 d P) (G*Q) 2 1 128 27 w by
    obtain ⟨d,hd⟩ := this
    obtain ⟨V,hv⟩ := parameter h d
    refine ⟨_,V,hv,spectral_grid hp d,?_⟩
    intro G hg hk w hw hn
    by_cases he : w = 0
    · subst w
      obtain ⟨_,h₀⟩ := simple_at h s.origin
      exact h₀ (.inr hk)
    exact hd G hg w he hw hn
  by_cases he : ∃ w, w ≠ 0 ∧ 0 < f.rootMultiplicity w ∧ w^5 ≠ z^5
  · obtain ⟨t,ht,ht',ht₅⟩ := he
    obtain ⟨d,hd⟩ := simple_at h (s.other t ht' ht₅)
    refine ⟨d,?_⟩
    intro G hg w hw hw' hw₅ v hv
    exact hd (G := G) (.inl rfl) v (transport (character (m := 26) (spectral_grid hp d))
      (character (m := 325) (hg.mul hq)) (by decide) ht
      (s.single w t hw ht hw' ht' hw₅ ht₅) hv)
  exact ⟨0,fun _ _ w hw hw' hw₅ => (he ⟨w,hw,hw',hw₅⟩).elim⟩

end J2.FiveQuad

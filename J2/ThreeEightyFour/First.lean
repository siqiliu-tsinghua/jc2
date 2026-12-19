module

public import J2.ThreeEightyFour.Table
public import J2.ThreeEightyFour.Quartet
import J2.ThreeEightyFour.Triangle
public import J2.Residue.LevelZero
public import J2.Path.SideOrbits
public import J2.Cover.Masses

/-! # Excluding three fourfold centres at height 24 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

namespace Quartets

omit [CharZero K] [IsAlgClosed K] in
theorem vanish (h : Exterior 3 4 24 8 12 150 2 P Q f J)
    (hp : Level (dir 1 2) P 36) (hq : Level (dir 1 2) Q 48) :
    AtIndex P Q 36 400 30 0 ∧ AtIndex P (y K*Q) 36 400 30 0 ∧
    AtIndex Q (P^3) 48 400 125 0 := by
  have hd : (border P).natDegree = 36 := by rw [h.first,natDegree_pow,h.degree]
  have hn : border P ≠ 0 := by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero
  have hl : Level (dir 1 2) (y K*Q) 49 := ((bound_y _ _).mul hq).mono (by decide)
  have hu : Level (dir 1 2) (P^3) 108 := (hp.pow 3).mono (by decide)
  exact ⟨above_level hp hq hn hd (by decide) (by decide) (by decide),
    above_level hp hl hn hd (by decide) (by decide) (by decide),
    above_level hq hu (by rw [h.second]; exact pow_ne_zero _ h.monic.ne_zero)
      (by rw [h.second,natDegree_pow,h.degree]) (by decide) (by decide) (by decide)⟩

theorem impossible (h : Exterior 3 4 24 8 12 150 2 P Q f J)
    (hp : Level (dir 1 2) P 36) (hq : Level (dir 1 2) Q 48)
    (hs : ((0:K)::[a,b]).Nodup) (ht : ∀ z ∈ [0,a,b], f.rootMultiplicity z = 4) : False := by
  obtain ⟨hv,hu,hw⟩ := vanish h hp hq
  have h₀ := ht 0 (by simp)
  have h₁ := ht a (by simp)
  have h₂ := ht b (by simp)
  have hl : ∀ z ∈ [0,a,b], 0 < f.rootMultiplicity z := by intro z hz; rw [ht z hz]; decide
  have hd : ([0,a,b].map (fun z => f.rootMultiplicity z)).sum = 12 := by simp [h₀,h₁,h₂]
  obtain ⟨v,hv',hx⟩ := hv.all_roots (c := 1) (r := 3) (by simpa using h.first)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide) hs hl hd
  obtain ⟨u,hu',hy⟩ := hu.all_roots (c := 1) (r := 3) (by simpa using h.first)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide) hs hl hd
  obtain ⟨w,hw',hz⟩ := hw.all_roots (c := 1) (r := 4) (by simpa using h.second)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide) hs hl hd
  have hc (z : K) (h' : z ∈ [0,a,b]) :
      u z = z*v z ∧ TwinLaw J (v z) (w z) := by
    have e₁ := hx z h'
    have e₂ := hy z h'
    have e₃ := hz z h'
    rw [ht z h'] at e₁ e₂ e₃
    rw [map_pow] at e₃
    exact point h (ht z h') e₁ e₃ e₂
  have ha : a ≠ 0 := by intro e; simp [e] at hs
  have hb : b ≠ 0 := by intro e; simp [e] at hs
  have hab : a ≠ b := by intro e; simp [e] at hs
  obtain ⟨_,hg⟩ := h.clock
  obtain ⟨e₁,l₁⟩ := hc a (by simp)
  obtain ⟨e₂,l₂⟩ := hc b (by simp)
  exact cancel h.jn (hc 0 (by simp)).2 l₁ l₂ ha (positions hg h.degree ha hb hab h₀ h₁ h₂ h.monic)
    (by simpa [add_assoc] using hv') (by simpa [(hc 0 (by simp)).1,e₁,e₂] using hu')
    (by simpa [add_assoc] using hw')

end Quartets

open Quartets

theorem track1 (g : Routed P Q H z 3 4 84 12 12 4 4 1 4 3 3 ⟨84,12,[(⟨84,12,9,1,12⟩,[4, 4])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨R,l,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨U,V,J,h,_,hp,hq⟩ := input g.toBranch s
  obtain ⟨xs,hn,hd,ho',_⟩ := Cover.large ho 0
  rw [hl] at hd
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hd
  apply impossible h hp hq hn
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact ho.order_zero
  have he := (ho' z hz).1
  simpa [hl] using he

end J2.ThreeEightyFour

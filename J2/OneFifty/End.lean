module

public import J2.OneFifty.Terminal
public import J2.Path.Apply

/-! # Closing the sole track from degree 150 through degree 155 -/

@[expose] public section
noncomputable section
namespace J2
open Sieve Residue

theorem Sieve.to155 : closedTracks 150 155 = [
    track 2 3 40 10 40 10 5 1 10 4 6 ⟨40,5,[]⟩ [40]] := by decide +kernel

namespace OneFifty

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K}

theorem Heavy.nonzero (h : Heavy P Q z) (hv : Vanishes P (Q^3) 12 160 71) : False := by
  obtain ⟨U,V,path,h',t⟩ := terminal_chart h.pos
  exact terminal h' t (Value.power_shifts (h.half hv) (by decide) path)

theorem exclude_pair (h : Branch P Q H z 50 2 3 40 10 5 1 10 4 6) : False := by
  obtain ⟨P,Q,R,f,J,w,t,h,hw,ht,htw,h₀,hw₆,ht₂⟩ := profile h
  obtain ⟨U,V,u,path,hh⟩ := resolve (h.chart hw₆ (by decide))
  obtain ⟨W,hc⟩ := table_cube h
  have he : entry W 71 19 ≠ 0 := fun h₇₁ =>
    hh.nonzero (Value.power_shifts (focus h hw₆ h₀ hc h₇₁) (by decide) path)
  obtain ⟨S,hs⟩ := sharp h hc he
  obtain ⟨_,hA⟩ := light h h₀
  obtain ⟨_,hB⟩ := light h ht₂
  obtain ⟨_,hV⟩ := contacts hh.pos
  obtain ⟨_,hW⟩ := contacts hh.neg
  obtain ⟨g,hg,hg'⟩ := hh.square
  have hu : u ≠ -u := fun h => hh.nz (by linear_combination (1/2)*h)
  exact impossible hs h.equation h.jn h.first h.monic h.degree ht.symm hw.symm htw hA hB
    (path.contact hh.chart.first hh.tie.first) hg hg' hu hV hW

theorem exclude (t : Track) (ht : t ∈ closedTracks 150 155) : t.excluded K := by
  rw [to155,List.mem_singleton] at ht
  subst t
  intro P Q H z h
  exact exclude_pair h.toBranch

end OneFifty
end J2

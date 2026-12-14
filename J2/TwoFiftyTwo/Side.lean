module

public import J2.Path.SideValues
public import J2.Poles.Angle

/-! # The extra heavy centre on the ramified side of slope 13/4 -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- On the side of slope 13/4 all heavy roots have order three. A first
width at most 11/2 would force a bad child with data (6,4,2). -/
theorem vanishing : SideVanish K 2 3 21 9 3 22 := by
  intro P Q k i N w hl hi ht h hv
  have hk := h.heavy
  have h₀ : k = 3 := by omega
  subst k
  obtain ⟨U,V,a,b,d,e,path,g,t,u,hs⟩ := h.resolve
  have hD := u.weight
  have he := u.source
  have hd := u.dp
  have hb := u.bp
  have hlt : 22*b < 4*a := by
    rcases hs with h₁|⟨h₁,L,w,h₂⟩
    · omega
    obtain ⟨z,l,v,_,hc⟩ := g.descend t u h₁ w h₂
    have hu := Nat.le_of_dvd (by decide : 0 < 9*3-21) v.step
    by_contra! hn
    have hs : d = 6 := by omega
    have ha : e = 4 := by omega
    subst d e
    have hm := v.smaller
    have hj := v.heavy
    have h₂ : l = 2 := by omega
    have hx := hc.survives le_rfl
    rw [h₂,show Sieve.survives 2 3 2 6 4 2 = false by decide +kernel] at hx
    contradiction
  apply (hv.shifts (by decide) path).early (by decide) t.ap t.bp t.first t.second
  · have := Nat.mul_le_mul_left b hi
    omega
  have := Nat.mul_le_mul_left b (show 105 ≤ N by omega)
  omega

end J2.TwoFiftyTwo

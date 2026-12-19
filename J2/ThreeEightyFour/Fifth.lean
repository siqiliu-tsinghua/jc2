module

public import J2.ThreeEightyFour.Table
public import J2.ThreeEightyFour.Eights
import J2.Residue.LevelZero
import J2.Path.SideOrbits
import J2.Cover.Masses
import J2.Residue.RootSum

/-! # The two centres of order eight on the side of slope seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

namespace Eights

theorem impossible (h : Exterior 3 4 32 6 16 208 2 P Q f J) (h₀ : AtOrigin P Q)
    (hp : Level (dir 1 2) P 48) (hq : Level (dir 1 2) Q 64)
    (hs : ((0:K)::[a]).Nodup) (hz : f.rootMultiplicity 0 = 8)
    (ha : f.rootMultiplicity a = 8) : False := by
  have hd : (border P).natDegree = 48 := by rw [h.first,natDegree_pow,h.degree]
  have hn : border P ≠ 0 := by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero
  have hw : Level (dir 1 2) (y K*Q) 65 := ((bound_y _ _).mul hq).mono (by decide)
  have hv : AtIndex P Q 48 400 37 0 := above_level hp hq hn hd (by decide) (by decide) (by decide)
  have hu : AtIndex P (y K*Q) 48 400 37 0 := above_level hp hw hn hd (by decide) (by decide) (by decide)
  have hl : ∀ x ∈ [0,a], 0 < f.rootMultiplicity x := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> omega
  obtain ⟨v,hv',hx⟩ := hv.all_roots (c := 1) (r := 3) (by simpa using h.first)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide) hs hl (by simp [hz,ha])
  obtain ⟨u,hu',hy⟩ := hu.all_roots (c := 1) (r := 3) (by simpa using h.first)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide) hs hl (by simp [hz,ha])
  have e₀ := hx 0 (by simp)
  have e₁ := hx a (by simp)
  have f₀ := hy 0 (by simp)
  have f₁ := hy a (by simp)
  rw [hz] at e₀ f₀
  rw [ha] at e₁ f₁
  have hne : a ≠ 0 := by intro e; simp [e] at hs
  have h₁ : v a = 0 := by
    simpa [relation h hz e₀ f₀,relation h ha e₁ f₁,hne] using hu'
  simp [h₁] at hv'
  rw [hv'] at e₀
  apply h₀
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using e₀

end Eights

theorem track5 (g : Routed P Q H z 3 4 80 16 24 8 4 1 8 3 6 ⟨80,16,[(⟨80,16,7,1,16⟩,[8])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨R,l,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨U,V,J,h,h₀,hp,hq⟩ := Eights.input g.toBranch s ho.order_zero
  obtain ⟨xs,hn,hd,ho',_⟩ := Cover.large ho 0
  rw [hl] at hd
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hd
  apply Eights.impossible h h₀ hp hq hn ho.order_zero
  simpa [hl] using (ho' a (by simp)).1

end J2.ThreeEightyFour

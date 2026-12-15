module

public import J2.LightEight.Lock

/-! # The three exterior groups force symmetric first-order boundary data -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z g d₀ d₁ ε : K}
variable {M T A B : K[X]} {m : K}
open Check (value)
variable {o l h' u' v' : K}
variable {r s h j₀ j₁ : K}
open Good IsLocalRing DoubleSeven.Extra
variable {D : ValuationSubring K} [CharP (ResidueField D) 5189] {ι : Fin 5}

structure Boundary (M : K[X]) (u : K) : Prop where
  same : M.eval 0 = M.eval 1
  left : -(derivative M).eval 0 = u*M.eval 0
  right : (derivative M).eval 1 = u*M.eval 1

variable [CharZero K]

private theorem fixed (s : Solution w b e g x y F G H)
    (h₀ : Station M (C β*F) (C β^2*G) (C β^3*H) α J (-1) 0 (β*(w-1)) p ν x y)
    (h₁ : Station M (C β*F) (C β^2*G) (C β^3*H) α J 1 1 (β*w) p ν x y)
    (h : Chosen D ι p ν x y) : ∃ u, Boundary M u ∧ Red D u (markU ι) := by
  obtain ⟨a,ha,hl⟩ := h₀.force s (.inl ⟨rfl,rfl⟩) (by simp [mid])
  obtain ⟨b,hb,hr⟩ := h₁.force s (.inr ⟨rfl,rfl⟩) (by simp [mid])
  obtain ⟨hw,rfl,hu⟩ := lock h ha hb s.split s.left s.right
  exact ⟨_,⟨station_equal h₀ h₁ hw,by simpa using hl,by simpa using hr⟩,hu⟩

variable [IsAlgClosed K]

theorem boundary (D : ValuationSubring K) [CharP (ResidueField D) 5189]
    (h : Three P Q R f J a b c u w) (hm : Sextic f M) :
    ∃ ι v, Boundary M v ∧ Red D v (markU ι) := by
  obtain ⟨W,hW⟩ := h.toTwin.clear
  obtain ⟨α,F,G,H,o⟩ := hW.rows h.toTwin
  obtain ⟨τ,v,hv⟩ := tests h
  obtain ⟨d₀,p,ν,x,y,h₀⟩ := station h.toTwin hm (.inl ⟨rfl,rfl⟩) hW o
  obtain ⟨d₁,q,μ,s,z,h₁⟩ := station h.toTwin hm (.inr ⟨rfl,rfl⟩) hW o
  have raw : Raw P Q R W f J α a b c u w τ v F G H := ⟨h.toTwin,hW,o,hv⟩
  obtain ⟨β,d,t,E,L,B,N,hn,_,_,rfl,rfl,rfl,tab⟩ := raw.table
    (by rw [h₀.point.first]; exact h₀.point.unit) (by rw [h₁.point.first]; exact h₁.point.unit)
  obtain ⟨ι,g₀⟩ := Extra.choose D h₀.point.angle
  obtain ⟨κ,g₁⟩ := Extra.choose D h₁.point.angle
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,hg⟩ := agree tab hn h₀.point h₁.point g₀ g₁ o.nz
  obtain ⟨e,g,hs⟩ := hg.solve
  exact ⟨ι,fixed hs h₀ h₁ g₀⟩

end J2.LightEight

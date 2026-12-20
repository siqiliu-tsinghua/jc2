module

public import J2.ThreeEightyNine.TwoWindow
public import J2.ThreeEightyNine.TwoJet

/-! # A joint vanishing criterion on the three local charts -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K}

def mid (b : K) := subst (x K) (MvPolynomial.C b*x K + x K^3*y K)

structure Charts (P Q : Plane K) (A b : K) (a : K → Arc K) : Prop where
  middle : Bound (inward 3 1) (subst (x K) (shiftY 1 b) (left2 P)) (-54)
  arc : ∀ z, z^2 = A → (a z).Holds z (left2 P) (right2 Q)

theorem Twin.charts (g : Twin P Q R T f J A 4) :
    ∃ (b : K) (a : K → Arc K), Charts P Q A b a := by
  obtain ⟨b,hb⟩ := g.middle
  have ha (z : K) : ∃ a : Arc K, z^2 = A → a.Holds z (left2 P) (right2 Q) := by
    by_cases hz : z^2 = A
    · obtain ⟨a,h⟩ := g.arc hz (g.site_initial (.inr rfl) hz).1
      exact ⟨a,fun _ => h⟩
    exact ⟨.quiet 0,fun h => (hz h).elim⟩
  choose a ha using ha
  exact ⟨b,a,hb,ha⟩

theorem Twin.vanish (g : Twin P Q R T f J A 4) (h : Charts P Q A b a)
    (ht : Tested P Q 2 G i v) (hi : i ≤ 750) (h₀ : x K^(i+1-723) ∣ mid b G)
    (hw : ∀ z, z^2 = A → (a z).Clear z i G) : v = 0 := by
  by_contra hv
  have ht' : Sample (left2 P) (G*right2 Q) 66 3000 i v := ht
  obtain ⟨z,k,u,hk,he,hh,hu⟩ := ht'.pole (by decide) (by omega) hv
  by_cases hz : z = 0
  · subst z
    obtain rfl : k = 18 := by have := g.origin; omega
    simp only [center,map_zero,add_zero,subst_id] at hh
    have hd := hh.shift hk (by decide : 0 < 1) b
    rw [map_mul] at hd
    have hm : mid b G = zoom 3 1 (subst (x K) (shiftY 1 b) G) := by
      simp [mid,zoom,shiftY,subst_subst,add_comm]
    rw [hm] at h₀
    have := hd.terminal_weight (k:=3) hu hk (g.source.shear 1 b) (by decide)
      (by omega) (by decide) (by decide) h.middle h₀
    omega
  obtain ⟨hs,hm⟩ := g.outer z hz (he.symm ▸ hk)
  obtain rfl : k = 24 := he.symm.trans hm
  exact h.arc z hs hi hu hh (hw z hs)

end J2.ThreeEightyNine.Eights

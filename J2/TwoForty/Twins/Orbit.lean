module

public import J2.TwoForty.Twins.Frame
public import J2.TwoForty.Twins.Simple
public import J2.Residue.ConjugatePair

/-! # Agreement of the four conjugate residues on the quarter-integral split -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Twins
open Polynomial Twin Residue

variable {K : Type*} [Field K] {P Q U V A B H T D G M N : Plane K} {f g F S E : Polynomial K}
    {α β J z δ w ε : K} {a b d e r k : ℕ}
variable [CharZero K] [IsAlgClosed K]

namespace Right

variable (u : Right P Q U V g S β J 23 4 5 13 1)
include u

theorem rotations :
    g.rootMultiplicity 0 = 1 ∧ ∃ a : K, a ≠ 0 ∧ (∀ t : K, t^4 = a^4 → g.rootMultiplicity t = 1) ∧
      ∀ t, 0 < g.rootMultiplicity t → t^4 ≠ a^4 → t = 0 := by
  obtain ⟨L,hL⟩ := u.orbits
  have hd := hL.total
  rw [u.side.degree] at hd
  have := u.cap 0
  have hd' : L.natDegree = 1 := by omega
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root L (by rw [degree_eq_natDegree hL.ne,hd']; simp)
  have hbn : b ≠ 0 := by intro h; subst b; exact hL.nz hb
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 4)
  have hn : a ≠ 0 := by intro h; subst a; exact hbn (by rw [← ha]; norm_num)
  have hp := (rootMultiplicity_pos hL.ne).mpr hb
  refine ⟨by omega,a,hn,?_,?_⟩
  · intro t ht
    have ht' : t ≠ 0 := fun h => pow_ne_zero 4 hn (by rw [← ht,h]; norm_num)
    have := u.cap t
    rw [hL.order ht',ht,ha] at this ⊢
    omega
  intro t ht hx
  by_contra hn'
  rw [hL.order hn'] at ht
  rw [ha] at hx
  have := Cover.two_orders hL.ne hx
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem character : Cover.Character 1 4 3 (y K^4*(-child 23 4 15 V)) := by
  have hh : Cover.Character 1 4 3 (child 23 4 15 V) :=
    u.hq.focus_character_of_dvd (by decide) (by decide) (by decide)
  intro t ht
  have hs := hh t ht
  simp only [dilate,map_mul,map_neg,map_pow,subst_y,pow_one,mul_pow] at hs ⊢
  rw [← map_pow,ht,map_one,one_mul]
  linear_combination -y K^4*hs

theorem fourth (hv : Twin.Moment (child 23 4 10 U) (-(child 23 4 15 V)) G 6 0)
    (he : border G = X^4) : False := by
  obtain ⟨h₀,a,ha,ho,hh⟩ := u.rotations
  have hP : Cover.Character 1 4 2 (child 23 4 10 U) :=
    u.hp.focus_character_of_dvd (by decide) (by decide) (by decide)
  have hf := u.side
  obtain ⟨L,R,hp,_⟩ := prepared (P := child 23 4 10 U)
    (by rw [hf.first]; exact hf.monic.pow _)
    (m := 10) (by rw [hf.first,natDegree_pow,hf.degree]) (by decide) (by decide : 0 < 128)
    (y K^4*(-child 23 4 15 V))
  have hz := congr_six hf u.cap hv (w := entry R 6 9) (H := y K^4)
    ⟨L,R,hp,rfl⟩ (c := 1) (by simp [he])
  rw [one_mul] at hz
  apply at_simple hf (ho a rfl) (G := y K^4) (by simp [ha])
  refine Cover.orbit_zero hp (hf.denominator hp) hf.monic hf.degree
    ((rootMultiplicity_pos hf.monic.ne_zero).mp (by omega)) (by decide) hP u.character
    (by decide) (a := 1) (by decide) (by decide) (by decide) (by decide) ha
    (ho a rfl) ho ?_ hz.symm
  intro t ht hn
  rw [hh t ht hn,h₀]
  exact mute hf h₀ (by simp)

end Right

end J2.TwoForty.Twins

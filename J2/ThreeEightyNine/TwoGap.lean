module

public import J2.ThreeEightyNine.TwoRoute
import J2.Orbit363.Return
import J2.Local.Congruence
import J2.Approx.Power

/-! # Parity doubles the spacing at an odd numerator -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

def spacing (i j : ℕ) := if i%2 = 1 then 2*j else j

namespace Twin

theorem central_even (g : Twin P Q R T f J A 3) {m : Exponent}
    (hm : m ∈ (center z (central P)).support) : 2 ∣ m 0 := by
  obtain ⟨_,e⟩ := Orbit363.shift_focus (k:=1) (m:=30) g.central_region.large z 0
  rw [show subst (x K) (shiftY 0 z) = center z by simp [shiftY,center]] at e
  change Cluster.focus 1 1 30 (subst (x K) (shiftY 1 z) (left2 P)) = center z (central P) at e
  rw [← e] at hm
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  have ht := g.parity.shift (.inr (by decide) : z = 0 ∨ 1 ≡ 1 [MOD 2]) _ hd
  rw [idx_left,wt_inward,Nat.cast_one]
  unfold Nat.ModEq at ht
  omega

theorem central_gaps (g : Twin P Q R T f J A 3) (z : K) (hc : i.Coprime j) :
    Gaps (spacing i j) (col (front (center z (central P)) k i j)) := by
  intro a b ha hb hab
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) ha
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hb
  obtain ⟨D,hD⟩ := g.central_even (mem_face_iff.mp hd).1
  obtain ⟨U,hU⟩ := g.central_even (mem_face_iff.mp ht).1
  have h₁ := inward_term hd
  have h₂ := inward_term ht
  rw [he,hD] at h₁
  rw [ht',hU] at h₂
  have hv : 2*j ∣ i*(b-a) := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab.le]
    refine ⟨(D:ℤ)-U,?_⟩
    push_cast
    zify at h₁ h₂
    linear_combination h₂-h₁
  have hs : spacing i j ∣ b-a := by
    unfold spacing
    split
    next ho =>
      have ht : i.Coprime 2 := Nat.coprime_two_right.mpr ⟨i/2,by omega⟩
      exact (ht.mul_right hc).symm.dvd_of_dvd_mul_left hv
    next => exact hc.symm.dvd_of_dvd_mul_left ((dvd_mul_left j 2).trans hv)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hs
  omega

theorem central_cut (g : Twin P Q R T f J A 3)
    (hk : 0 < k) (hs : Starts (center z (central P)) k)
    (hi : 0 < i) (hj : 1 < j) (hc : i.Coprime j) (hl : i*k < j*24)
    (hp : Bound (inward i j) (center z (central P)) (-((i:ℤ)*k)))
    (hw : Wide (front (center z (central P)) k i j)) :
    6*spacing i j ≤ k ∧ ∀ w : K,
      let l := (border (reindex (inward i j) (-((i:ℤ)*k)) 1 (center z (central P)))).rootMultiplicity w
      6 ∣ l ∧ (6*spacing i j+l ≤ k ∨ spacing i j*l ≤ k) := by
  let U := center z (central P)
  let H := col (front U k i j)
  have hb : 0 < j := by omega
  have ht : J2.Split U U (front U k i j) 1 1 k i j :=
    ⟨hw.ne,homogeneous_face _ _ _,hw,hs.front_height hi j,1,1,one_ne_zero,one_ne_zero,by simp⟩
  have hd : H.natDegree = k := hs.front_degree hi hb
  have ho (w : K) : 6 ∣ H.rootMultiplicity w := g.second_orders hk hs hi hb hl hp w
  have hz : H.rootMultiplicity 0 < H.natDegree := by
    refine lt_of_le_of_ne (order_le_degree _ _) fun he => ?_
    exact hj.ne' (ht.integer hb hc hk (he.trans hd))
  have hg : Gaps (spacing i j) H := g.central_gaps z hc
  obtain ⟨t,_,hpos,hm⟩ := hg.order_at_zero (ht.col_ne hb) hz
  have hh : 6*spacing i j+H.rootMultiplicity 0 ≤ k := by
    have := Nat.mul_le_mul_left (spacing i j) (Nat.le_of_dvd hpos (ho t))
    rw [hd] at hm
    omega
  rw [hp.border_reindex]
  refine ⟨by omega,fun w => ⟨ho w,?_⟩⟩
  by_cases he : w = 0
  · subst w; exact Or.inl hh
  exact Or.inr ((hg.order_bound he).trans_eq hd)

end Twin

end J2.ThreeEightyNine.Eights

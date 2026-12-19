module

public import J2.ThreeEightyNine.EightCentral
public import J2.Residue.ExteriorMoment
import J2.Moment.FactorWeight

/-! # Exterior coordinates of the three-point moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {r j : ℕ}

namespace Three

omit [CharZero K] [IsAlgClosed K] in
theorem exterior_source (g : Three P Q R T f J p n) :
    Source (reindex (dir p 1) 66 1 P) (zoom (p*4-1) p (invert 4 99 Q))
      (66-6*p) (p*387) (1-2*(p:ℤ)) := by
  have hp := g.split.pos
  have hp' := g.split.limit
  have ht : Residue.Table P Q R 66 99 4 := g.table
  have hsrc : Source (invert 4 66 P) (invert 4 99 Q) 258 387 2 :=
    ht.source g.source (by decide) (by decide) (by decide)
  let a := p*4-1
  have ha : a+1 = p*4 := by unfold a; omega
  obtain ⟨hh,hw⟩ := Residue.tilt ht.first g.split.level ha
  have hx := hsrc.change (by decide) (by omega : a*66 ≤ p*258) hh
  rw [hw,show p*258-a*66 = 66-6*p by omega,
    show (p:ℤ)*2-a = 1-2*(p:ℤ) by omega] at hx
  simpa [a] using hx

omit [CharZero K] [IsAlgClosed K] in
theorem position (g : Three P Q R T f J p n) (hn : entry (T j) (3+r) 65 ≠ 0) :
    ∃ l : ℕ, 66-6*p+l+p*r = p*387+j+1 ∧
      ∀ N : ℕ, ∃ W : Plane K, Piece (reindex (dir p 1) 66 1 P)
        (y K^j*zoom (p*4-1) p (invert 4 99 Q)) (reindex (dir p 1) 66 1 P) W 66 N ∧
        entry W l 65 ≠ 0 := by
  have hp := g.split.pos
  have hp' := g.split.limit
  have ht : Residue.Table P Q R 66 99 4 := g.table
  obtain ⟨d,l,hd,hl,hw⟩ := ht.exterior_moment (g.rows j) hp g.split.level
    (show p*4-1+1 = p*4 by omega) hn
  refine ⟨l,?_,hw⟩
  rcases g.remaining with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

theorem read (g : Three P Q R T f J p n) (hn : entry (T j) (3+r) 65 ≠ 0) :
    ∃ (z : K) (k : ℕ), 0 < k ∧ (faceCol (dir p 1) 66 P).rootMultiplicity z = k ∧
      66-6*(p:ℤ) ≤ ((j:ℤ)+1-↑(p*r))*k ∧
      (z = 0 → p = 2 → n = 3 → (162:ℤ) ≤ (3*((j:ℤ)+1-↑(p*r))-j)*30) := by
  obtain ⟨l,hl,hw⟩ := g.position hn
  obtain ⟨W,hh,hW⟩ := hw (l+2*(66-6*p)+1)
  obtain ⟨z,k,U,V,hk,_,hz,hV,hU,hV'⟩ := hh.pole (by decide) (by omega : l < _) hW
  have hb : Bound (dir p 1) P 66 := by simpa [Level] using g.split.level
  rw [hb.border_reindex] at hz
  change (faceCol (dir p 1) 66 P).rootMultiplicity z = k at hz
  have hp := g.split.pos
  have hp' := g.split.limit
  have hc : (1-2*(p:ℤ))*k ≤ ↑(66-6*p) :=
    (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)).trans (by omega)
  have hd : (↑(66-6*p):ℤ)+l-↑(p*387) = j+1-↑(p*r) := by omega
  refine ⟨z,k,hk,hz,?_,?_⟩
  · have hw' := hV.power_weight hk hU (by omega) hV'
      ((g.exterior_source.multiple (y K^j)).centered z) hc
    rw [hd] at hw'
    omega
  rintro rfl rfl rfl
  have ho : k + 6*(2*3) = 66 := by rw [← hz]; exact g.split.order
  obtain rfl : k = 30 := by omega
  simp only [center,map_zero,add_zero,subst_id] at hV
  have hv : x K^j ∣ zoom 1 3 (y K^j) := by
    rw [map_pow,show zoom 1 3 (y K) = x K^1*y K from subst_y _ _,pow_one,mul_pow]
    exact dvd_mul_right _ _
  have hw' := hV.factor_weight hk hU (by omega) hV' g.exterior_source hc
    (by decide : 0 < 1) (by decide : 0 < 3) (by decide) (by simpa using g.inward_three) hv
  rw [hd] at hw'
  exact hw'

/-- The moments in row `3+r` vanish strictly before column `p*r+2`. -/
theorem support (g : Three P Q R T f J p n) (hn : entry (T j) (3+r) 65 ≠ 0) :
    p*r+2 ≤ j := by
  obtain ⟨z,k,hk,hz,hb,hh⟩ := g.read hn
  by_contra! hj
  have ht := hb.trans (mul_le_mul_of_nonneg_right
    (show (j:ℤ)+1-↑(p*r) ≤ 2 by omega) (Int.natCast_nonneg k))
  by_cases h : z = 0
  · subst z
    have ho : k+6*(p*n) = 66 := by rw [← hz]; exact g.split.order
    rcases g.cases with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
    · have := hh rfl rfl rfl
      omega
    all_goals omega
  have hc : k ≤ 6*n := by rw [← hz]; exact g.split.cap g.toBoard h
  rcases g.cases with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> omega

end Three

end J2.ThreeEightyNine.Eights

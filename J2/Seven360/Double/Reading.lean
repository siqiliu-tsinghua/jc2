module

public import J2.Seven360.Double.Profile
public import J2.MomentOrder.FirstLight
public import J2.Moment.FactorWeight
public import J2.Residue.Sharp

/-! # Local multiplicity estimates through the second visible coefficient -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open MomentOrder Moment

variable {v : K} {y' : ℕ → K → ℕ → K}

theorem read_weight (h : Source P Q 8 12 (-1)) (hn : 23 ≤ n) (hi : i ≤ 6)
    (hk : 0 < k) (hw : ((i:ℤ)-4)*k < 8)
    (hv : Value P (y K^j*Q) k n i v) : v = 0 := by
  obtain ⟨B,R,hr,hb,rfl⟩ := hv
  by_contra hu
  have ht := Ratio.weight hr hk hb (by omega : i+2*8 < n) hu ((ratio_of_source h).multiply _)
    (by omega)
  norm_num at ht
  rw [show 8+(i:ℤ)-12 = (i:ℤ)-4 by omega] at ht
  omega

theorem read_after (h : Source P Q 8 12 (-1)) (hn : 23 ≤ n)
    (hz : z ∈ f.roots.toFinset) (hk : f.rootMultiplicity z = k)
    (hp : 0 < k) (hm : k ≤ 10)
    (ha : ∀ l ≤ 6, Readings P Q f n l 12 (y' l))
    (hj : j ≤ 12) (hj' : 0 < j) : y' 5 z j = 0 := by
  refine first_light (ratio_of_source h) ha hz hk hp (by omega) (by omega)
    (by decide) (by norm_num;omega) ?_ hj hj'
  intro l hl
  have hv := ha l (by omega) z hz 0 (by decide)
  rw [hk] at hv
  exact read_weight (h.centered z) hn (by omega) hp
    ((mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)).trans_lt (by decide)) hv

theorem read_six_small (h : Source P Q 8 12 (-1)) (hn : 23 ≤ n)
    (hz : z ∈ f.roots.toFinset) (hk : f.rootMultiplicity z = 4)
    (ha : ∀ l ≤ 6, Readings P Q f n l 12 (y' l))
    (hj : j ≤ 12) (hj' : 0 < j) : y' 6 z j = 0 := by
  refine first_light (ratio_of_source h) ha hz hk (by decide) (by decide) (by omega)
    le_rfl (by decide) ?_ hj hj'
  intro l hl
  have hv := ha l (by omega) z hz 0 (by decide)
  rw [hk] at hv
  exact read_weight (h.centered z) hn (by omega) (by decide) (by omega) hv

omit [CharZero K] [IsAlgClosed K] in
theorem zoom_power (b j : ℕ) : x K^j ∣ zoom 1 b (y K^j) := by
  rw [map_pow,show zoom 1 b (y K) = x K^1*y K from subst_y _ _,pow_one,mul_pow]
  exact dvd_mul_right _ _

theorem read_six_ten (h : Source P Q 8 12 (-1)) (hn : 23 ≤ n)
    (hp : Bound (inward 1 2) P (-10)) (hj : 3 ≤ j)
    (hv : Value P (y K^j*Q) 10 n 6 v) : v = 0 := by
  obtain ⟨B,R,hr,hb,rfl⟩ := hv
  by_contra hu
  have ht := hr.factor_weight (by decide) hb (by omega : 6+2*8 < n) hu h (by decide)
    (by decide : 0 < 1) (by decide : 0 < 2) (by decide) hp (zoom_power 2 j)
  omega

theorem read_six_eight (h : Source P Q 8 12 (-1)) (hn : 23 ≤ n)
    (hz : z ∈ f.roots.toFinset) (hk : f.rootMultiplicity z = 8)
    (ha : ∀ l ≤ 6, Readings P Q f n l 12 (y' l))
    (hj : j ≤ 12) (hj' : 2 ≤ j) : y' 6 z j = 0 := by
  have hs := h.centered z
  have hv (i j : ℕ) (hi : i ≤ 6) (hj : j ≤ 12) :
      Value (center z P) (y K^j*center z Q) 8 n i (y' i z j) := by
    rw [← hk]; exact ha i hi z hz _ hj
  obtain ⟨B,R,hr,hb,he⟩ := hv 6 j le_rfl hj
  rw [← he]
  by_cases hw : Bound (inward 1 1) (center z P) (-8)
  · by_contra hu
    have ht := hr.factor_weight (by decide) hb (by omega : 6+2*8 < n) hu hs (by decide)
      (by decide : 0 < 1) (by decide : 0 < 1) (by decide) hw (zoom_power 1 j)
    omega
  refine MomentOrder.centered hr hb (by decide) (ratio_of_source hs) (by decide)
    (by omega) (by omega) ?_
  intro p hp
  obtain ⟨D,S,hS,hD,_⟩ := hv 6 p le_rfl (by omega)
  refine ⟨S,replace_factor hS hr (hD.trans hb.symm),fun l hl => ?_⟩
  rcases lt_or_eq_of_le (show l ≤ 5 by omega) with hl'|rfl
  · exact read_weight hs hn (by omega) (by decide) (by omega) ⟨D,S,hS,hD,rfl⟩
  by_cases hp' : p = 0
  · subst p
    rw [pow_zero,one_mul] at hS
    by_contra ht
    exact hw (hS.sharp (by decide) hD (by omega : 5+2*8 < n) ht hs
      (by decide) (by decide) (by decide))
  exact (Value.unique ⟨D,S,hS,hD,rfl⟩ (hv 5 p (by decide) (by omega)) (by omega)).trans
    (read_after h hn hz hk (by decide) (by decide) ha (by omega) (by omega))

end Double

end J2.Seven360

module

public import J2.ThreeEightyFour.Table
public import J2.RationalMoment.BelowRatio
public import J2.RationalMoment.Segment
public import J2.HorizontalStep.Filter
public import J2.Residue.Horizontal

/-! # The seven lowest moments at the second horizontal point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Light
open Polynomial Residue Poles Sieve Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem regular (g : Routed P Q H z 3 4 72 24 69 24 3 1 3 2 11 ⟨69,3,[]⟩)
    (h : Horizontal P Q T 3 4 72 24) {j : ℕ} (hj : j ≤ 6) (ht : w ≠ 0)
    (hr : Fraction P (y K^j*Q) 72 f R) (hn : slice R 71 ≠ 0) :
    f.rootMultiplicity w+(slice P 72).rootMultiplicity w ≤ (slice R 71).rootMultiplicity w := by
  obtain ⟨ha,_,ho⟩ := h.top_orders
  have hp := (h.minimal.horizontal h.left).bound
  by_cases hl : 0 < (row T).rootMultiplicity w
  · have h₁ : (row T).rootMultiplicity w = 3 := by
      have hh := Cover.two_orders h.ne ht
      rw [h.order_zero g.centered,h.degree] at hh
      have hm := h.mem_rows g.centered g.toBranch (show 24 < 69 by decide)
        (lo := 384) (hi := 384) (by decide) (by decide)
      have hv : HorizontalStep.rows (afterNine 384 384) 3 4 72 24 69 (denominator 3 2) =
          [[69,3]] := by rw [to384]; decide +kernel
      change masses (row T) ∈ HorizontalStep.rows _ _ _ _ _ 69 _ at hm
      rw [hv,List.mem_singleton] at hm
      have hu := (masses_mem (row T)).mpr ⟨w,(GD.root_mem h.ne).mpr hl,rfl⟩
      simp [hm] at hu
      change (row T).rootMultiplicity w + 69 ≤ 72 at hh
      omega
    have hw := h.translate w
    obtain ⟨_,_,hh⟩ := first_slope hw.minimal hw.data.left_pos hl
      (hw.minimal.horizontal hw.left) (h.bottom w)
    obtain ⟨u,v,huv,hs⟩ := primitive hh
    rw [h₁] at hs
    obtain ⟨p,q,l,e⟩ := hs.segment huv hw.minimal hw.data
    obtain ⟨hd,hd'⟩ := HorizontalStep.coordinates g.toBranch h.toNormal e (by decide)
    change 3 ∣ p at hd
    change 3 ∣ q at hd'
    have h₀ := e.left
    have hp' : p = 0 := by omega
    subst p
    obtain ⟨he,he',_⟩ := e.primitive_pair
    have hl' : l = 3 := by
      rw [← he,Nat.sub_zero,Nat.gcd_eq_left (by omega)]
    subst hl'
    have hu : u = 1 := he'.symm
    subst hu
    have hv := e.rise
    obtain ⟨hv',_,_,_,hq,_⟩ := e.negative_data hw.minimal hw.data (by decide)
    have heq : mixed 1 v = dir (-(v:ℤ)) 1 := by funext i; fin_cases i <;> simp
    have heq' : (3:ℤ)*(1*24-v*3) = ↑(3*q:ℕ) := by omega
    have hb := e.top.bound
    simp only [Nat.cast_ofNat,Nat.cast_one,heq,heq'] at hb
    obtain ⟨L,hor,hl⟩ := e.column_orbits
    have ho' : Orbits (border (reindex (dir (-(v:ℤ)) 1) (↑(3*q:ℕ)) 1 (translateX w P)))
        L v (3*q) := by
      rw [hb.border_reindex,← heq,← heq']
      exact hor
    exact hr.regular_below_ratio (t := 8) hp g.minimal.keller ha hn (by omega) (by omega)
      (by omega) (by rw [ho,h₁]; omega) hb ho'.order_zero (e := 9) (by
        intro a ha'
        rw [ho'.order ha']
        exact (order_le_degree _ _).trans hl.le) (by omega) (by decide)
  have hw : Bound (dir (-7) 1) (translateX w P) 72 := by
    intro i hi
    have := hp.translateX_y w i hi
    rw [wt_axis] at this
    rw [wt_dir]
    norm_num at this
    omega
  exact hr.regular_at_limit (d := 7) (E := 72) hp g.minimal.keller ha hn (by decide)
    (by omega) (by decide) (by rw [ho]; omega) hw (by intro; omega)

end J2.ThreeEightyFour.Light

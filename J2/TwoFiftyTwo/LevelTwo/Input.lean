module

public import J2.Poles.DataLevel
public import J2.Cover.Orbit
public import J2.Residue.Select
public import J2.Path.Apply

/-! # The common level-two reduction at degree 252 -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.LevelTwo
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {z : K} {k : ℕ}

theorem input (g : Branch P Q H z 84 2 3 70 14 7 1 28 6 k) (hk : 6 ≤ k) :
    ∃ U V R J w, Data 2 3 28 6 14 2 U V R (GD.unitLeading (col H)) J ∧
      (GD.unitLeading (col H)).rootMultiplicity w = k ∧ k < 14 ∧
      ∀ t, t ≠ w → (GD.unitLeading (col H)).rootMultiplicity t ≤ 4 := by
  obtain ⟨_,_,_,J,h,_,_⟩ := Cover.full g (γ := 8) rfl rfl
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 4 := by
    rw [GD.unit_order g.col_ne]
    have := g.col_zero
    omega
  obtain ⟨U,V,R,hU⟩ := h.reduce_level (l := 2) (by decide) (by decide) rfl
    (by decide) (by omega) (by omega) (by intro u _ hu; norm_num at hu; omega)
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have ht := g.column_positions ho
  have hd := ht.total
  rw [h.degree] at hd
  have hh := order_le_degree L (z^7)
  have := ht.order_zero
  refine ⟨U,V,R,J,z^7,hU,?_,by omega,?_⟩
  · rw [ht.order (pow_ne_zero _ g.root_ne),pow_one,hz]
  intro t hn
  by_cases he : t = 0
  · rw [he,h₀]
  have := Cover.two_orders ht.ne hn
  rw [ht.order he,pow_one]
  omega

/-- Only the distinguished root can contribute at index 31. -/
theorem vanish (g : Branch P Q H z 84 2 3 70 14 7 1 28 6 k) (hk : 6 ≤ k) :
    ∃ U V : Plane K, Chart U V 2 3 28 6 k ∧ Vanishes U V (2*k) 512 31 := by
  obtain ⟨U,V,R,J,w,h,hw,hk',hs⟩ := input g hk
  have hh : entry R 31 (2*14-1) = 0 := by
    by_contra hn
    have := h.table.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this
    norm_num at this
  have ht := (h.table.forward 512).select
    (show (border U).rootMultiplicity w = 2*k by rw [h.first,order_pow h.monic.ne_zero,hw])
    (by omega) (by omega) (i := 31) (by decide) h.toFace.source (by
      intro t hn _
      have := hs t hn
      rw [h.first,order_pow h.monic.ne_zero]
      norm_num
      omega)
  rw [hh] at ht
  exact ⟨_,_,h.chart hw (by omega),ht⟩

end J2.TwoFiftyTwo.LevelTwo

module

public import J2.TwoFiftyFive.Nine.Reverse
public import J2.TwoTen.Nine.Expansion
public import J2.Residue.UnitLeading
public import J2.TwoForty.Triple.Balance
public import J2.Residue.LinearWeight

/-! # A nonzero first moment for every shear on the reverse quintic -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R W : Plane K}
    {f g : Polynomial K} {a J z : K}

open TwoForty.First

def probe (z : K) := y K-MvPolynomial.C z*x K

omit [CharZero K] [IsAlgClosed K] in
theorem probe_parity (z : K) : Congruent (probe z) 2 1 := by
  intro d hd
  unfold probe at hd
  rw [sub_eq_add_neg,← neg_mul] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h|h
  · exact congruent_X _ _ _ _ h
  rw [← map_neg] at h
  exact (congruent_C (-z) 2).mul (congruent_X _ _ _) d h

omit [CharZero K] [IsAlgClosed K] in
theorem probe_bound (z : K) : Bound (dir 1 1) (probe z) 1 :=
  (bound_y _ _).sub ((bound_x _ _).C_mul _)

theorem Column.signal (h : Column P Q R f a J) (hw : Piece P (probe z*Q) P W 50 256) :
    entry W 5 49 ≠ 0 := by
  intro hz
  have hx : Vanishes (center a P) (center a (probe z*Q)) 18 256 5 := by
    refine Cover.orbit_zero hw h.first h.monic h.degree
      ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.origin]; decide)) (by decide)
      (character h.parityP) (character ((probe_parity z).mul h.parityQ))
      (by decide) (a := 1) (by decide) (by decide) (by decide) (by decide) h.nz h.plus ?_ ?_ hz
    · intro t ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with rfl|rfl
      · exact h.plus
      exact h.minus
    intro t ht hn
    have hl := h.light t (fun he => hn (by rw [he])) (fun he => hn (by rw [he,neg_sq]))
    rintro v ⟨_,_,hr,hb,he⟩
    by_contra h'
    have := hr.power_weight (by omega) hb (by decide : 5+2*10 < 256)
      (he.trans_ne h') ((h.source.multiple (probe z)).centered t) (by omega)
    omega
  have t := h.tie h.plus
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero a
  rw [h.plus] at hF
  have form := t.endForm (h.chart h.plus (by decide)) Shifts.refl h.first h.second
    (h.centered a) hF (d := 1) rfl (by decide) rfl
  rw [← pow_one Q] at hx
  obtain ⟨T,hd,hr,hdiv⟩ := hx.unit_leading (by simp [probe,h.nz]) (by decide)
    t.ap t.bp t.first t.second rfl (by decide) form.da
  rw [pow_one] at hdiv
  exact TwoTen.Nine.fifth form (by norm_num [h.jn]) hd hdiv hr

theorem Sheet.backward (h : Sheet P Q R f g a J) (z : K) :
    ∃ W, Piece (invert 1 50 P) ((y K-MvPolynomial.C z)*invert 1 75 Q) (invert 1 50 P) W
      50 256 ∧ entry W 22 49 ≠ 0 := by
  obtain ⟨U,ht⟩ := table (m := 50) (n := 76) h.table.monic (by decide) (by decide : 0 < 1)
    h.hp.bound ((probe_bound z).mul h.hq.bound)
  have hh := ht.reverse 256
  have he : invert 1 76 (probe z*Q) = (y K-MvPolynomial.C z)*invert 1 75 Q := by
    have hy : reindex (dir 1 1) 1 1 (y K) = y K := by
      simpa using reindex_xy (dir 1 1) 1 0 1 (1:K)
    change reindex (dir 1 1) (1+75) _ _ = _
    rw [(probe_bound z).reindex_mul h.hq.bound,probe,map_sub,reindex_C_mul,hy,
      show reindex (dir 1 1) 1 1 (x K) = 1 from reindex_x K _,mul_one]
    rfl
  rw [he] at hh
  exact ⟨_,hh,(ht.reverse_entry (i := 5) (u := 22) (j := 49) rfl).trans_ne
    (h.signal (ht.forward 256))⟩

theorem Sheet.pole (h : Sheet P Q R f g a J) (z : K) :
    ∃ w k, WeightedPole (invert 1 50 P) (y K-MvPolynomial.C z) 40 2 w k := by
  obtain ⟨U,ht⟩ := table (m := 50) (n := 75) h.table.monic (by decide) (by decide : 0 < 1)
    h.hp.bound h.hq.bound
  obtain ⟨_,hw,hn⟩ := h.backward z
  exact hw.weighted_pole (by decide) (by decide : 22+2*40 < 256) hn
    (ht.source (E' := 40) (F' := 60) h.source (by decide) rfl rfl) (by decide)

end J2.TwoFiftyFive.Nine

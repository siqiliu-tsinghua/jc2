module

public import J2.SixteenFive.Input
public import J2.Path.Apply

/-! # Exclusion of the split of mass sixteen on the crossing of step four -/

@[expose] public section
noncomputable section
namespace J2.SixteenFive
open Polynomial Residue Poles Fifteen37

variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J δ : K} {f g A B T L : K[X]} {m n i j l k : ℕ}
open scoped Classical
variable [CharZero K] [IsAlgClosed K]

def moment (c : K) (T : K[X]) (δ : K) (l : ℕ) :=
  c*(T.coeff (3+l) + if l = 3 then δ else 0)

omit [IsAlgClosed K] in
theorem nonzero (hc : Center U V u J T) (hd : Correction U V g J u δ)
    (hn : J ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) :
    minorAt (moment (u/a) T δ) 0 * minorAt (moment (u/a) T δ) 1 ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := hc.equations.nonzero (by simp [hu,hn]) hd.square
  have hw := pow_ne_zero 2 (div_ne_zero hu ha)
  apply mul_ne_zero
  · convert mul_ne_zero hw h₁ using 2
    norm_num [minorAt,moment]
    ring
  convert mul_ne_zero hw h₂ using 2
  norm_num [minorAt,moment]
  ring

theorem sixteen (h : Focus 16 P Q R f J) : False := by
  obtain ⟨U,V,g,J',u,a,hg,hs⟩ := input h
  obtain ⟨T,ht⟩ := central hg.toFace hg.zero hg.column
  obtain ⟨S,hS⟩ := MomentOrder.moment_table (show Residue.Table P Q R 48 72 5 from h.table)
    (by decide) (by decide) 6
  have hv := h.selected (.inr rfl) (g := slice S (48-1)) ⟨S,hS.forward 100,rfl⟩
    (i := 11) (j := 6) (by decide)
  obtain ⟨δ,hd⟩ := hg.correction (hs.value (by decide) hv rfl)
  refine h.blocked (.inr rfl) (nonzero ht hd hg.jn hg.unit hs.unit) ?_
  intro j i v hj hi hv
  by_cases he : 11*i < 85+5*j
  · rw [hs.lower hj hv he,ite_eq_right (by omega)]
  let l := 11*i-(85+5*j)
  have hl : l+(85+5*j) = 11*i := by unfold l; omega
  have hx := hg.combine ht hd hj (by omega) (hs.value hj hv hl)
  split
  next he =>
    rw [ite_eq_left (by omega),show l = 3+j/2 by omega] at hx
    simp only [moment,show (j/2 = 3) ↔ (j = 6) by omega]
    have := hs.unit
    field_simp
    linear_combination hx
  rw [ite_eq_right (by omega)] at hx
  exact (mul_eq_zero.mp hx).resolve_left hs.unit

theorem exclude (g : Routed P Q H z 2 3 88 24 88 24 4 1 8 3 16 ⟨88,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := Fifteen37.focus g.toBranch (by decide +kernel)
  exact sixteen h

end J2.SixteenFive

module

public import J2.ThreeThirtyFive.Move
public import J2.MomentOrder.Sparse
public import J2.Poles.EqualityCap
public import J2.Poles.SingleMoment
public import J2.GD.LinearResidue
public import J2.IntegralAxis.Lower
public import J2.Path.Covered
public import J2.Path.Apply

/-! # Isolating two triple roots for the residue of Q over the square of P -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyFive
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] {P Q U V H T : Plane K} {z J v : K} {f : K[X]}
    {i m N r s c k p : ℕ}

open scoped Classical
variable [CharZero K] [IsAlgClosed K] {a : K}

omit [CharZero K] [IsAlgClosed K] in
private theorem square_border (h : Face 2 5 11 9 11 P Q f J) :
    border (P^2) = f^4 := by rw [map_pow,h.first,← pow_mul]

omit [CharZero K] in
private theorem moved (h : Face 2 5 11 9 11 P Q f J) (ha : f.rootMultiplicity a = 3)
    (hi : i < 256) (past : ∀ j < i, Quiet (P^2) Q 256 j)
    (path : Shifts 2 5 9 3 (center a P) (center a Q) U V)
    {W : Plane K} (hv : Value (center a (P^2)) (W*center a Q) 12 256 i v) :
    Value (U^2) (W*V) 12 256 i v := by
  have hb := square_border h
  have hm : (border (P^2)).Monic := hb.symm ▸ h.monic.pow 4
  have ho : (border (P^2)).rootMultiplicity a = 12 := by rw [hb,order_pow h.monic.ne_zero,ha]
  obtain ⟨G,hg,ht⟩ := pull_weight (p := 2) (i := i) (N := 256) (v := v) path
    (by decide : 0 < 12) W
  apply ht
  rw [← map_pow]
  refine first_weights ?_ hi (fun j hj => (past j hj).at_order hm ho (by decide)) hg hv
  intro j hj
  exact FivePair.Functional.exists_at (i := j) (N := 256) hb h.monic h.degree
    (by decide) (by decide) (by omega) ha (by decide) Q

private def capacity (i : ℕ) := if i < 14 then 0 else if i < 17 then 1 else 2

private theorem sparse (h : Face 2 5 11 9 11 P Q f J)
    (hc : (group f 3).card ≤ 2) (hs : ∀ z, f.rootMultiplicity z ≠ 3 → f.rootMultiplicity z ≤ 1)
    (hi : i ≤ 17) (past : ∀ j < i, Quiet (P^2) Q 256 j) :
    Sparse (P^2) Q 44 256 44 55 i := by
  refine sparse_group (square_border h) h.monic.ne_zero hc (w := capacity i) ?_ ?_
  · unfold capacity
    split_ifs <;> omega
  intro a ha q v hq hv
  by_cases hz : f.rootMultiplicity a = 3
  · rw [hz] at hv
    obtain ⟨U,V,path,_,t⟩ := (h.chart hz (by decide)).forced
      (by decide +kernel) (by decide : Nat.Coprime 17 5) rfl
    have hw := moved h hz (by omega) past path hv
    have hy : Bound (inward 17 5) (y K^q) (-((17:ℤ)*↑(capacity i))) := by
      have := hq hz
      exact ((bound_y K (inward 17 5)).pow q).mono (by rw [inward_one];omega)
    refine hw.early (by decide) t.ap t.bp (t.first.inward_power 2) (hy.initial_mul t.second).1 ?_ ?_
    all_goals unfold capacity; split_ifs <;> omega
  have ha' := hs a hz
  rw [show f.rootMultiplicity a = 1 by omega,mul_one,map_pow] at hv
  obtain ⟨B,S,g,hb,hw⟩ := hv
  by_contra hn
  have hh := g.rational_weight (E := 44) (i := i) (by decide) hb (by omega) (by rwa [hw])
    (((h.source.centered a).multiple (y K^q)).denominator (by decide : 0 < 2)) (by decide)
  omega

private theorem quiet (h : IntegralAxis.UnitFace 2 5 11 9 2 P Q f J)
    (hc : (group f 3).card ≤ 2) (hs : ∀ z, f.rootMultiplicity z ≠ 3 → f.rootMultiplicity z ≤ 1)
    (hi : i ≤ 17) : Quiet (P^2) Q 256 i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hp : Level (dir 1 1) (P^2) 44 := (h.low.pow 2).mono (by decide)
    have hm : MonicY (P^2) 44 := by
      refine ⟨hp.axis_of_level (by decide),?_⟩
      have hd : (f^4).natDegree = 44 := by rw [natDegree_pow,h.degree]
      rw [hp.slice_corner,square_border h.toFace,← hd,coeff_natDegree,(h.monic.pow 4).leadingCoeff,map_one]
    obtain ⟨μ,d,hμ,hd,hcap⟩ := sparse h.toFace hc hs hi (fun j hj => ih j hj (by omega))
    refine isolate (by decide : 0 < 44) (by omega) hm.border_monic hm.border_degree hμ hcap ?_
    intro p hp'
    have hg : Bound (dir 1 1) (y K^p) p := ((bound_y K _).pow p).mono (by rw [dir_one];simp)
    obtain ⟨W,hw,he⟩ := Data.diagonal_test (N := 256) (i := i) hm (by decide) hp h.high hg (by omega)
    exact ⟨_,_,hw,he⟩

private theorem obstruction (h : IntegralAxis.UnitFace 2 5 11 9 2 P Q f J)
    (ha : f.rootMultiplicity a = 3) (hall : ∀ i ≤ 17, Quiet (P^2) Q 256 i) : False := by
  have hb := square_border h.toFace
  have hm : (border (P^2)).Monic := hb.symm ▸ h.monic.pow 4
  have ho : (border (P^2)).rootMultiplicity a = 12 := by rw [hb,order_pow h.monic.ne_zero,ha]
  obtain ⟨U,V,path,hc,t⟩ := (h.chart ha (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 17 5) rfl
  have hv := (hall 17 le_rfl).at_order hm ho (by decide) 1
  rw [pow_one] at hv
  have hw := moved h.toFace ha (by decide) (fun j hj => hall j hj.le) path hv
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero a
  rw [ha] at hg
  have he := t.endForm hc path h.first h.second (h.centered a) hg (d := 4) rfl (by decide) rfl
  obtain ⟨R,hd,hr,hdiv⟩ := hw.weighted_power_leading (p := 2) (m := 6) (by decide)
    t.ap t.bp t.first t.second (MomentLead.y K _ _) rfl (by decide) he.da
  exact GD.linear_residue (q := 4) (w := 1) (p := 1) (j := 2) (e := 1) (d := 1)
    he.da he.db he.first he.second he.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd (by simpa only [pow_one] using hdiv) (hr.trans (zero_mul _))

theorem triples (g : Routed P Q H z 2 5 55 11 55 11 11 2 11 9 3 ⟨55,11,[]⟩) : False := by
  obtain ⟨U,V,J,h⟩ := IntegralAxis.unit g.toBranch (γ := 13) rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨a,_,ha,hl⟩ := g.toBranch.orbit_bound (l := 1) (by decide) (by decide +kernel)
  apply obstruction h (ha a rfl)
  intro i hi
  refine quiet h ?_ (fun z hz => hl z (fun he => hz (ha z he))) hi
  have hsub : group (GD.unitLeading (col H)) 3 ⊆ ({a,-a} : Finset K) := by
    intro w hw
    have ho := (mem_group (by decide : 0 < 3)).mp hw
    have he : w^2 = a^2 := by
      by_contra hn
      have := hl w hn
      omega
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp he
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

end J2.ThreeThirtyFive

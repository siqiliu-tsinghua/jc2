module

public import J2.Poles.SingleMoment
public import J2.GD.QuadraticFirst
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # The single multiple roots at degree 231 -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyOne
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {J z : K}

theorem first_single (h : Data 3 11 3 2 6 4 P Q R f J)
    (hz : f.rootMultiplicity 0 = 4) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) :
    False := by
  obtain ⟨_,_,_,g⟩ := h.diagonal_data (by decide) (by decide) (by decide) (by decide)
    (z := 0) (by omega) (by omega)
  obtain ⟨_,_,_,α,u,hs⟩ := g.double_side (by decide) (by decide) rfl (z := 0) (by omega) (by omega)
  obtain ⟨S,ht⟩ := u.table.power_table (by decide : 0 < 3) (by decide) (by decide)
    (quad_level α)
  have he := u.table.double_moment u.source (by decide) (by decide) rfl rfl (by decide) hs
    (by decide) (q := 6) rfl ht
  have hv := u.single_moment ht (by decide) hz (by decide) (by decide) hl
    (by decide) (N := 200) (by decide) (by decide) he
  have hc := u.at_zero hz (by decide)
  obtain ⟨_,_,path,_,t⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 8 11) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  have ha := hc.first.column_degree t.ap t.bp t.first
  have hb := hc.second.column_degree t.ap t.bp t.second
  have hj := t.end_eqn u.equation (d := 1) rfl (by decide) rfl
  obtain ⟨T,hd,hr,hdiv⟩ := hv.weighted_power_leading (by decide) t.ap t.bp t.first t.second
    (MomentLead.quad (by decide)) rfl (by decide) ha
  exact GD.linear_residue (q := 5) (d := 1) (w := 2) (p := 1) (j := 3) (e := 2)
    ha hb (fun _ => t.first.initial_gap t.coprime) (fun _ => t.second.initial_gap t.coprime)
    hj (by norm_num [u.jn]) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl hd
    (by simpa only [initialCol,pow_one] using hdiv) (hr.trans (zero_mul _))

theorem fourth_test {B : ℕ} (u : Face 2 7 3 2 B P Q f J)
    (hz : f.rootMultiplicity 0 = 4)
    (hv : Value (P^2) (y K*Q) (2*(2*4)) 200 10 0) : False := by
  have hc := u.at_zero hz (by decide)
  obtain ⟨_,_,path,_,t⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 5 7) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  have ha := hc.first.column_degree t.ap t.bp t.first
  have hb := hc.second.column_degree t.ap t.bp t.second
  have hj := t.end_eqn u.equation (d := 1) rfl (by decide) rfl
  obtain ⟨T,hd,hr,hdiv⟩ := hv.weighted_power_leading (by decide) t.ap t.bp t.first t.second
    (MomentLead.y K _ _) rfl (by decide) ha
  exact GD.linear_residue (q := 5) (d := 2) (w := 1) (p := 1) (j := 2) (e := 3)
    ha hb (fun _ => t.first.initial_gap t.coprime) (fun _ => t.second.initial_gap t.coprime)
    hj (by norm_num [u.jn]) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl hd
    (by simpa only [initialCol,pow_one] using hdiv) (hr.trans (zero_mul _))

theorem second_single (h : Data 2 7 3 2 9 4 P Q R f J)
    (hz : f.rootMultiplicity 0 = 4) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) :
    False := by
  obtain ⟨_,_,_,g⟩ := h.diagonal_data (by decide) (by decide) (by decide) (by decide)
    (z := 0) (by omega) (by omega)
  obtain ⟨_,_,_,u,hs⟩ := g.triple_side (by decide) rfl (z := 0) (by omega) (by omega)
  obtain ⟨S,ht⟩ := u.table.power_table (by decide : 0 < 2) (by decide) (by decide)
    (show Level (dir 1 1) (y K) 1 from bound_y K _)
  have he := u.table.triple_moment u.source rfl rfl (by decide) (by decide) hs
    (by decide) (q := 9) rfl ht
  have hv := u.single_moment ht (by decide) hz (by decide) (by decide) hl
    (by decide) (N := 200) (by decide) (by decide) he
  exact fourth_test u.toFace hz hv

theorem fifth_test {B : ℕ} (u : Face 3 7 3 2 B P Q f J)
    (hz : f.rootMultiplicity 0 = 5)
    (hv : Value (P^2) (y K*Q) (2*(3*5)) 200 4 0) : False := by
  have hc := u.at_zero hz (by decide)
  obtain ⟨_,_,path,_,t⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 4 7) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  have ha := hc.first.column_degree t.ap t.bp t.first
  have hb := hc.second.column_degree t.ap t.bp t.second
  have hj := t.end_eqn u.equation (d := 1) rfl (by decide) rfl
  obtain ⟨T,hd,hr,hdiv⟩ := hv.weighted_power_leading (by decide) t.ap t.bp t.first t.second
    (MomentLead.y K _ _) rfl (by decide) ha
  exact GD.quadratic_first_residue (q := 7) (w := 1) (p := 1) (j := 2) (e := 1)
    ha hb (fun _ => t.first.initial_gap t.coprime) (fun _ => t.second.initial_gap t.coprime)
    hj (by norm_num [u.jn]) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl hd
    (by simpa only [initialCol,pow_one] using hdiv) (hr.trans (zero_mul _))

theorem third_single (h : Data 3 7 3 2 9 4 P Q R f J)
    (hz : f.rootMultiplicity 0 = 5) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) :
    False := by
  obtain ⟨_,_,_,g⟩ := h.diagonal_data (by decide) (by decide) (by decide) (by decide)
    (z := 0) (by omega) (by omega)
  obtain ⟨_,_,_,u,hs⟩ := g.triple_side (by decide) rfl (z := 0) (by omega) (by omega)
  obtain ⟨S,ht⟩ := u.table.power_table (by decide : 0 < 2) (by decide) (by decide)
    (show Level (dir 1 1) (y K) 1 from bound_y K _)
  have he := u.table.triple_moment u.source rfl rfl (by decide) (by decide) hs
    (by decide) (q := 3) rfl ht
  have hv := u.single_moment ht (by decide) hz (by decide) (by decide) hl
    (by decide) (N := 200) (by decide) (by decide) he
  exact fifth_test u.toFace hz hv

theorem first (h : Branch P Q H z 21 3 11 15 6 3 1 3 2 4) : False := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  apply first_single (g.translate (z^3))
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  exact hl _ (by simpa using ht)

theorem third (h : Branch P Q H z 33 3 7 24 9 3 1 3 2 5) : False := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  apply third_single (g.translate (z^3))
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  exact hl _ (by simpa using ht)

end J2.TwoThirtyOne

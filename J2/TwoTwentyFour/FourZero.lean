module

public import J2.GD.LinearResidue
public import J2.Residue.GridCarry

/-! # The fourfold origin after the split of (64,224) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour
open MvPolynomial Residue

namespace Third

variable {K : Type*} [Field K] {P Q : Plane K} {i : ℤ}

def weight (a : K) := y K-C a*x K

theorem at_four (a : K) (T : Plane K) :
    ∃ W, test 17 7 0 a (zoom 17 7 (x K^(3-2)*T)) (weight a) = x K^17*W ∧
      border W = Polynomial.X := by
  refine ⟨y K+x K^4*zoom 17 7 T,?_,by simp⟩
  simp only [test,weight,zoom,map_sub,map_zero,map_mul,map_pow,subst_y,subst_x,subst_C]
  ring

variable [CharZero K] [IsAlgClosed K]

theorem ordinary (h : Chart P Q 2 7 10 5 4) (hv : Value P Q 8 240 51 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := 17) (b := 7) (by decide +kernel) (by decide) rfl
  obtain ⟨J,hn,hj⟩ := h'.equation
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  have he := t.end_eqn hj (d := 2) rfl (by decide) rfl
  obtain ⟨R,hd,hr,hdiv⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second rfl (by decide) ha
  exact GD.linear_residue (A := initialCol U 17 7 8) (B := initialCol V 17 7 28)
    (q := 5) (d := 3) (w := 0) (p := 1) (j := 1) (e := 5)
    ha hb (fun _ => t.first.initial_gap t.coprime) (fun _ => t.second.initial_gap t.coprime)
    he (by norm_num [hn]) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl hd
    (by simpa using hdiv) (hr.trans (zero_mul _))

theorem weighted (h : Chart P Q 2 7 10 5 4) (hg : Grid P 1 2 i)
    (hv : ∀ a : K, Value (P^2) (weight a*Q) 16 240 34 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := 17) (b := 7) (by decide +kernel) (by decide) rfl
  obtain ⟨J,hn,hj⟩ := h'.equation
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  have he := t.end_eqn hj (d := 2) rfl (by decide) rfl
  obtain ⟨a,T,ht⟩ := path.grid_carry h hg (by decide : 2 ≤ 3) (by intro a ha he; omega)
  have hc : Carry (center 0 (P^2)) (center 0 Q) (U^2) V a (x K^(3-2)*T) := by
    simp only [center,map_zero,add_zero,subst_id]
    intro G m n j v hm hw
    have hh := @ht 2 1 G m n j v hm (by rw [pow_one]; exact hw)
    rwa [pow_one V] at hh
  have hw : Value (center 0 (P^2)) (center 0 (weight a*Q)) 16 240 34 0 := by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using! hv a
  obtain ⟨W,hW,h₀⟩ := at_four a T
  obtain ⟨R,hd,hr,hdiv⟩ := hc.leading hw (by decide) t.ap t.bp (t.first.inward_power 2)
    t.second hW rfl (by decide)
    (by rw [t.first.initial_power,Polynomial.natDegree_pow]; exact congrArg (2*·) ha)
  rw [h₀,t.first.initial_power] at hdiv
  exact GD.linear_residue (A := initialCol U 17 7 8) (B := initialCol V 17 7 28)
    (q := 5) (d := 2) (w := 1) (p := 1) (j := 2) (e := 3)
    ha hb (fun _ => t.first.initial_gap t.coprime) (fun _ => t.second.initial_gap t.coprime)
    he (by norm_num [hn]) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl hd
    (by simpa using hdiv) (hr.trans (zero_mul _))

end Third

end J2.TwoTwentyFour

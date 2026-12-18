module

public import J2.Twenty375.Marked
public import J2.Twenty375.Decic
public import J2.NinePair.Read
public import J2.TwoTen.Nine.Sixth

/-! # The constant term at a ninefold child records the sixth amplitude -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


open GD Ninefold
open scoped Classical

private theorem remainder (hd : A.natDegree = 18) (hu : u ≠ 0)
    (ht : T.eval 0 = v)
    (hh : (C u*X^3*B-A*T).natDegree ≤ 16) :
    Amplitude A (X^2*B) (v/u) := by
  obtain ⟨S,hs⟩ := show X ∣ T-C v by
    rw [← sub_zero X,← map_zero (C : K →+* K[X]),dvd_iff_isRoot]
    simp [IsRoot,ht]
  let R := X^2*B-A*(C u⁻¹*S)
  let H := C u*X^3*B-A*T
  have he : X*R = C u⁻¹*(H+A*C v) := by
    have hi : C u⁻¹*C u = 1 := by rw [← map_mul,inv_mul_cancel₀ hu,map_one]
    unfold R H
    linear_combination -X^3*B*hi+C u⁻¹*A*hs
  have hH : H.natDegree ≤ 16 := hh
  have hd' : R.natDegree < A.natDegree := by
    have hx : (X*R).natDegree ≤ 18 := by rw [he]; compute_degree; omega
    have := FourAngle.strip natDegree_X (by decide) hx
    omega
  refine ⟨R,hd',?_,C u⁻¹*S,by unfold R; ring⟩
  have hv := congrArg (fun L : K[X] => L.coeff 18) he
  rw [show 18 = 17+1 by rfl,coeff_X_mul,coeff_C_mul,coeff_add,
    coeff_eq_zero_of_natDegree_lt (show H.natDegree < 17+1 by omega),zero_add,coeff_mul_C] at hv
  rw [leadingCoeff,hd,show 18-1 = 17 by rfl,hv]
  ring

private theorem small (hd : x K^7 ∣ P) (he : zoom 1 2 P = x K^30*U) :
    (border U).natDegree ≤ 16 := by
  obtain ⟨R,rfl⟩ := hd
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hh : X^(14+j) ∣ slice (zoom 1 2 (x K^7*R)) j := by
    rw [map_mul,map_pow,show zoom 1 2 (x K) = x K^2 by simp [zoom],← pow_mul,
      slice_x_pow_mul,slice_zoom,one_mul,pow_add,← mul_assoc]
    exact dvd_mul_right _ _
  rw [← entry_row U 30 j,← he,← slice_coeff]
  exact X_pow_dvd_iff.mp hh _ (by omega)

private theorem marked_residual (h : Lift P Q R f) (hz : f.rootMultiplicity z = 9)
    (hp : Bound (inward 1 2) (center z P) (-18))
    (hq : Bound (inward 1 2) (center z Q) (-27)) :
    (C (((derivative (mark f)).eval z)^3)*X^3*initialCol (center z Q) 1 2 27 -
      initialCol (center z P) 1 2 18*initialCol (center z R) 1 2 12).natDegree ≤ 16 := by
  let I (P : Plane K) (m : ℕ) := reindex (inward 1 2) (-(m:ℤ)) 1 (center z P)
  have h₁ : zoom 1 2 (center z P) = x K^18*I P 18 := zoom_eq hp
  have h₂ : zoom 1 2 (center z Q) = x K^27*I Q 27 := zoom_eq hq
  have h₃ : zoom 1 2 (center z R) = x K^12*I R 12 := zoom_eq (h.at_site z hz)
  have hm : z ∈ group f 9 := (mem_group (by decide)).mpr hz
  let F := nodes ((group f 9).erase z)
  let Y := zoom 1 2 (center z (vertical F))
  have hb : border Y = C ((derivative (mark f)).eval z) := by
    rw [mark,nodes_derivative hm]
    simp [Y,F,zoom_border (by decide : 0 < 1) (by decide : 0 < 2),border_center]
  have he : zoom 1 2 (center z (vertical (mark f))) = x K*y K*Y := by
    rw [mark,nodes_split hm,map_mul,map_sub,vertical_X,vertical_C,map_mul,center,map_sub,
      subst_y,subst_C,add_sub_cancel_right,map_mul]
    simp [Y,F,zoom,center]
  have hd := map_dvd (center z) h.division
  rw [map_pow,show center z (x K) = x K by simp [center],map_sub,map_mul,map_mul,map_pow] at hd
  have hu := small hd (U := (y K*Y)^3*I Q 27-I P 18*I R 12) (by
    rw [map_sub,map_mul,map_mul,map_pow,he,h₁,h₂,h₃]; ring)
  rw [map_sub,map_mul,map_mul,map_pow,map_mul,border_y,hb,mul_pow,mul_comm (X^3),← map_pow] at hu
  exact hu

private theorem at_origin (h : Lift P Q R f) (hz : f.rootMultiplicity z = 9) :
    (initialCol (center z R) 1 2 12).eval 0 = (coeffX R 6).eval z := by
  let S := reindex (inward 1 2) (-12) 1 (center z R)
  have he : zoom 1 2 (center z R) = x K^12*S := zoom_eq (h.at_site z hz)
  have ht := entry_zoom 1 (by decide : 0 < 2) (center z R) 6 0
  rw [he,show 2*6+1*0 = 12 by rfl,entry_row,coeff_zero_eq_eval_zero,← coeffX_coeff,
    coeffX_center,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add] at ht
  exact ht

def Signal (u J v : K) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ ∃ F G, Corner F G (J/u^5) ∧
    ∀ l, Agree 7 G (F*l) → v = u*l.coeff 6

private theorem read [CharZero K] (h : EndForm 2 3 9 2 A B u (2*J)) (hj : J ≠ 0)
    (ha : Amplitude A (X^2*B) v) : Signal u J v := by
  obtain ⟨f,g,t⟩ := h.compress (by norm_num [hj]) (by decide) (by decide)
    (by decide) (q := 22) rfl
  have hu := t.unit
  have hn : v ≠ 0 := by
    obtain ⟨R,hr,hv,hd⟩ := ha
    have hp : A ≠ 0 := by intro e; have := h.da; simp [e] at this
    have hh : A ∣ B-B%A := by
      refine ⟨B/A,?_⟩
      exact sub_eq_iff_eq_add.mpr (by rw [add_comm,EuclideanDomain.mod_add_div])
    have hs : (B%A).degree < 18 := by
      have hx := Polynomial.degree_mod_lt B hp
      rw [Polynomial.degree_eq_natDegree hp,h.da] at hx
      exact hx
    have hs' : R.degree < 18 := by
      rw [h.da] at hr
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hr)
    intro e
    rw [e,zero_mul,h.da] at hv
    exact TwoTen.Nine.sixth h (by norm_num [hj]) hs hh hs' hd hv
  have he := t.small.bracket t.large (pow_ne_zero _ hu) (pow_ne_zero _ hu) t.bp
    t.da.le t.db.le (by decide : 3*(2*9) = 2*(3*9)) (s := 22) rfl t.eqn
  have he' : (2*J)/(u^2*u^3*↑(2:ℕ)) = J/u^5 := by norm_num; field_simp
  rw [he'] at he
  refine ⟨hu,hn,f,g,⟨?_,?_,?_,?_,div_ne_zero hj (pow_ne_zero _ hu),he⟩,?_⟩
  · have := t.small.low; omega
  · have := t.large.low; omega
  · exact (coeff_zero_eq_eval_zero _).symm.trans t.small.base
  · exact (coeff_zero_eq_eval_zero _).symm.trans t.large.base
  intro l hl
  have hh := t.large.shift t.db.le 2
  rw [ha.compressed t.da (natDegree_mul_le.trans (by rw [natDegree_X_pow,t.db] :
    (X^2 : K[X]).natDegree+B.natDegree ≤ 2+3*9)) (by decide) (by decide : 0 < 6) rfl t.bp
    (pow_ne_zero _ hu) t.small.eqn hh.eqn hl]
  field_simp

theorem Lift.signal [CharZero K] [IsAlgClosed K] (h : Lift P Q R f) (g : Next P Q f J)
    (hz : f.rootMultiplicity z = 9) :
    Signal (amplitude f 9 z) J ((coeffX R 6).eval z/((derivative (mark f)).eval z)^3) := by
  have t := g.tie hz
  obtain ⟨F,hF,_⟩ := order_factor g.monic.ne_zero z
  rw [hz] at hF
  have ht := t.endForm (g.chart hz (by decide)) Shifts.refl g.first g.second
    (g.centered z) hF (d := 1) rfl (by decide) rfl
  rw [amplitude_factor hF]
  norm_num at ht
  exact read ht g.jn (remainder ht.da
    (pow_ne_zero _ (nodes_simple ((mem_group (by decide)).mpr hz))) (at_origin h hz)
    (marked_residual h hz t.first t.second))

end J2.Twenty375

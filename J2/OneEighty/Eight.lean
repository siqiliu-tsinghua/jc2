module

public import J2.OneEighty.Bridge

/-! # The 33/12 to 45/15 path of (120,180) -/

@[expose] public section
noncomputable section
namespace J2.OneEighty
open MvPolynomial Residue Poles OneFortyFour

variable {K : Type*} [Field K] {P Q R U H : Plane K} {z a b J : K} {l : ℕ}

theorem stage15 (hc : Chart P Q 2 3 15 3 12) (hp : Level (dir 1 5) P 30)
    (hq : Level (dir 1 5) Q 45) (hd : (border P).natDegree = 30) :
    ∃ (a J : K) (R : Plane K), a ≠ 0 ∧ Bridge 12 (C a*P) Q R J := by
  let a := (border P).leadingCoeff⁻¹
  have ha := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hc.first.ne)
  have hb : Bound (dir 1 (↑(5:ℕ))) (C a*P) (↑(30:ℕ)*↑(5:ℕ)) := hp.C_mul a
  have hm : MonicY (C a*P) 30 := by
    refine ⟨hb.axis_of_level (by decide),?_⟩
    rw [hb.slice_corner,map_mul,border_C,Polynomial.coeff_C_mul,← hd,
      Polynomial.coeff_natDegree,inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hc.first.ne),map_one]
  obtain ⟨R,ht⟩ := table hm (by decide) (by decide) hb (n := 45) hq
  obtain ⟨J,hn,hJ⟩ := hc.equation
  have ht' := Polynomial.C_ne_zero.mpr ha
  refine ⟨a,a*J,R,ha,by decide,ht,⟨?_,?_⟩,hc.second,mul_ne_zero ha hn,?_⟩
  · rw [map_mul,border_C]; exact mul_ne_zero ht' hc.first.ne
  · rw [map_mul,border_C,Polynomial.natTrailingDegree_mul ht' hc.first.ne,
      Polynomial.natTrailingDegree_C,zero_add,hc.first.ord]
  · simpa using (localJac_scale 30 45 P Q a 1).trans
      (show C (a*1)*localJac 30 45 P Q = C (a*J)*x K^72 by
        rw [mul_one,show localJac 30 45 P Q = C J*x K^72 from hJ,← mul_assoc,← map_mul])


open Polynomial in
theorem restore {f : Polynomial K} (hf : f ≠ 0) (z : K) :
    f.comp (Polynomial.X+Polynomial.C z) =
      Polynomial.C f.leadingCoeff*(GD.unitLeading f).comp (Polynomial.X+Polynomial.C z) := by
  rw [GD.unitLeading,mul_comp,C_comp,mul_left_comm,← map_mul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf),map_one,mul_one]

variable [CharZero K] [IsAlgClosed K]

theorem group33 (g : Bridge 12 P Q R J)
    (hp : Bound (inward 1 1) P (-24)) (hq : Bound (inward 1 1) Q (-36))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : border (child 24 P) = Polynomial.C a*(col H)^2)
    (hv : border (child 36 Q) = Polynomial.C b*(col H)^3)
    (hn : col H ≠ 0) (hd : (col H).natDegree = 12)
    (hr : (GD.unitLeading (col H)).rootMultiplicity z = 8)
    (hl : ∀ t : K, t ≠ z → (GD.unitLeading (col H)).rootMultiplicity t ≤ 1) : False := by
  have h₁ := Polynomial.leadingCoeff_ne_zero.mpr hn
  have h₂ := GD.unit_monic hn
  refine Group.impossible (f := (GD.unitLeading (col H)).comp (Polynomial.X+Polynomial.C z))
    (a := a*(col H).leadingCoeff^2) (b := b*(col H).leadingCoeff^3) ?_
    (g.shift z (by decide : 0 < 1) (by decide))
  refine ⟨mul_ne_zero ha (pow_ne_zero _ h₁),mul_ne_zero hb (pow_ne_zero _ h₁),
    h₂.comp (Polynomial.monic_X_add_C _) (by simp),?_,?_,?_,
    hp.subst (bound_x _ _) (bound_shiftY (by decide) _),
    hq.subst (bound_x _ _) (bound_shiftY (by decide) _),?_,?_⟩
  · rw [Polynomial.natDegree_comp,Polynomial.natDegree_X_add_C,mul_one,GD.unit_degree hn,hd]
  · rw [order_comp h₂.ne_zero (by simp),Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
      zero_add,hr]
  · intro t ht
    rw [order_comp h₂.ne_zero (by simp),Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    exact hl _ (by simpa using ht)
  · rw [Poles.inner,reindex_shear (by decide),border_center,← child,hu,
      Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,restore hn,mul_pow,
      map_mul,map_pow,mul_assoc]
  · rw [Poles.inner,reindex_shear (by decide),border_center,← child,hv,
      Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,restore hn,mul_pow,
      map_mul,map_pow,mul_assoc]

theorem exclude33 (h : Branch P Q H z 60 2 3 33 12 3 1 3 2 8)
    (s : PositiveSide P Q U 2 3 60 45 15 33 12 4 1 l 15 3) : False := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := h.powers
  obtain ⟨a',b',ha',hb',he,hf⟩ := s.powers
  obtain ⟨J,hj,hJ⟩ := h.minimal.keller
  have hu : Bound (mixed 4 1) P (↑(30:ℕ)) := s.first.bound
  have hv : Bound (mixed 4 1) Q (↑(45:ℕ)) := s.second.bound
  have hp : Bound (mixed 3 1) P (↑(6:ℕ)) := h.leading_left.bound
  have hq : Bound (mixed 3 1) Q (↑(9:ℕ)) := h.leading_right.bound
  have hz : (profile 1 U).rootMultiplicity 0 = 12 := s.col_zero
  have hn : profile 1 U ≠ 0 := s.col_ne
  let F := reindex (mixed 4 1) (↑(30:ℕ)) 1 P
  let G := reindex (mixed 4 1) (↑(45:ℕ)) 1 Q
  have hc : Chart F G 2 3 15 3 12 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,
      -1*J,mul_ne_zero (by simp) hj,?_⟩
    · simpa [F] using starts_reindex hu ha' he hn hz
    · simpa [G] using starts_reindex hv hb' hf hn hz
    · simpa [F,G] using column_source hu hv hJ
  have ht := hu.column
  have ht' := hv.column
  rw [h.degrees.left] at ht
  rw [h.degrees.right] at ht'
  have hd : (border F).natDegree = 30 := by
    unfold F
    rw [hu.border_reindex]
    change (col (face (mixed 4 1) _ P)).natDegree = _
    rw [show face (mixed 4 1) (↑(30:ℕ)) P = _ from he,map_mul,map_pow,col_C,
      Polynomial.natDegree_C_mul ha',Polynomial.natDegree_pow,s.col_degree]
  obtain ⟨c,J',R,hc',g⟩ := stage15 hc ht ht' hd
  obtain ⟨hp',hu'⟩ := connection hu hp (n := 24) rfl
  obtain ⟨hq',hv'⟩ := connection hv hq (n := 36) rfl
  have hs := Eightfold.profile h (.inr ⟨rfl,rfl⟩)
  refine group33 g (hp'.C_mul _) hq' (mul_ne_zero hc' ha) hb ?_ ?_ h.col_ne h.col_degree hs.1 hs.2
  · change border (child 24 (C c*reindex _ _ _ P)) = _
    rw [child,reindex_C_mul,map_mul,border_C,← child,hu',hp.border_reindex]
    change _ * col (face _ _ P) = _
    rw [show face (mixed 3 1) (↑(6:ℕ)) P = _ from h₁,map_mul,map_pow,col_C,map_mul,mul_assoc]
  · unfold G
    rw [hv',hq.border_reindex]
    change col (face _ _ Q) = _
    rw [show face (mixed 3 1) (↑(9:ℕ)) Q = _ from h₂,map_mul,map_pow,col_C]

end J2.OneEighty

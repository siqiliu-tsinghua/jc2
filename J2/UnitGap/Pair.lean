module

public import J2.UnitGap.Focus
public import J2.Poles.MonicChart
public import J2.Residue.LevelZero

/-! # Combining the two divisibilities on the outer slopes of a ten plus five split -/

@[expose] public section
noncomputable section
namespace J2.UnitGap
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}

structure Pair (z : K) (f : Polynomial K) (J : K) (P Q : Plane K) : Prop where
  nz : z ≠ 0
  main : Chart P Q 2 3 15 5 10
  side : Chart (center z P) (center z Q) 2 3 15 5 5
  degree : (border P).natDegree = 30
  left : Bound (inward 1 1) P (-20)
  right : Bound (inward 1 1) Q (-30)
  inner : Face 2 3 5 4 10 (focus 1 1 20 P) (focus 1 1 30 Q) f J
  zero : f.rootMultiplicity 0 = 1

theorem Pair.shear (h : Pair z f J P Q) (u : K) (hi : 1 < i) :
    Pair z f J (subst (x K) (shiftY i u) P) (subst (x K) (shiftY i u) Q) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have he (F : Plane K) : center z (subst (x K) (shiftY (i+1) u) F) =
      subst (x K) (shiftY (i+1) u) (center z F) := by
    simp only [center,shiftY,subst_subst,subst_x,subst_y,map_add,map_mul,subst_C,map_pow,
      add_right_comm]
  have h₁ : Bound (inward 1 1) P (-(↑(20:ℕ):ℤ)) := h.left
  have h₂ : Bound (inward 1 1) Q (-(↑(30:ℕ):ℤ)) := h.right
  refine ⟨h.nz,h.main.move (by omega) u,?_,?_,step_inward h₁ _ _,step_inward h₂ _ _,?_,h.zero⟩
  · rw [he,he]; exact h.side.move (by omega) u
  · rw [border_shear _ (by omega),h.degree]
  rw [focus_shear h₁,focus_shear h₂]
  exact h.inner.shear _ (by omega)

theorem Pair.vertex (h : Pair z f J P Q) : idx 0 30 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,← h.degree,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr h.main.first.ne

theorem Pair.ord (h : Pair z f J P Q) : (border P).rootMultiplicity 0 = 20 := by
  rw [row_order_zero,h.main.first.ord]

theorem Pair.outside (h : Pair z f J P Q) :
    Tall P 30 5 (border P) := by
  have hn := h.main.first.ne
  exact ⟨by decide,by decide,layer_border rfl hn _,
    not_full_of_order hn (z := 0) (by rw [h.ord];decide) (by rw [h.ord,h.degree];decide),
    by rw [h.degree];decide⟩

theorem Pair.inside (h : Pair z f J P Q) :
    Tall (focus 1 1 20 P) 10 4 (f^2) := by
  have hn := pow_ne_zero 2 h.inner.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.inner.first hn _,
    not_full_of_order hn (z := 0) ?_ ?_,?_⟩
  · rw [order_pow h.inner.monic.ne_zero,h.zero]; decide
  · rw [order_pow h.inner.monic.ne_zero,h.zero,natDegree_pow,h.inner.degree]; decide
  · rw [natDegree_pow,h.inner.degree]; decide

theorem Pair.border_form (h : Pair z f J P Q) :
    ∃ a : K, a ≠ 0 ∧ border P = C a*((X-C 0)^20*(X-C z)^10) := by
  have hn := h.main.first.ne
  have ha := leadingCoeff_ne_zero.mpr hn
  have ht : (border P).rootMultiplicity z = 10 := by
    have hh : (border (center z P)).rootMultiplicity 0 = 10 := by
      rw [row_order_zero,h.side.first.ord]
    rw [border_center,rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,
      ← rootMultiplicity_eq_natTrailingDegree] at hh
    exact hh
  refine ⟨_,ha,?_⟩
  have he := two_roots (GD.unit_monic hn) h.nz (a := 20) (b := 10)
    (by rw [GD.unit_degree hn,h.degree]) (by rw [GD.unit_order hn,h.ord])
    (by rw [GD.unit_order hn,ht])
  rw [map_zero,sub_zero,← he,GD.unitLeading,mul_comm (border P),← mul_assoc,← map_mul,
    mul_inv_cancel₀ ha,map_one,one_mul]

theorem Pair.cancel (h : Pair z f J P Q) (hp : Level (dir 1 1) P 30)
    (hq : Level (dir 1 1) Q 45) (hg : Level (dir 1 1) G d) (hi : 16+d < i)
    (hn : i < N) :
    ∃ v : K, Value P (G*Q) 20 N i v ∧
      Value (center z P) (center z (G*Q)) 10 N i (-v) := by
  have hw := above_level (γ := 1) hp (n := d+45)
    (by unfold Level at *; rw [Nat.cast_add,add_mul]; exact hg.mul hq)
    h.main.first.ne h.degree (by decide) (by decide) (i := i) (N := N) (by omega)
  obtain ⟨a,ha,hb⟩ := h.border_form
  obtain ⟨u,v,hu,hv,he⟩ := AtIndex.split (k := 20) (l := 10) hw (by decide) (by decide)
    hn ha (Ne.symm h.nz) hb
  refine ⟨u,by simpa only [center,map_zero,add_zero,subst_id] using hu,?_⟩
  rwa [show -u = v by linear_combination he]

variable [CharZero K] [IsAlgClosed K]

theorem Pair.pure (h : Pair z f J P Q) (hx : 0 < w 0) (hy : w 0 < w 1)
    (hp : Level w P 30) : ∃ u : K, PureRow w P 30 u := by
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hn := ht.faceCol_ne hx.ne'
  have hd := hp.faceCol_degree h.vertex hx (hx.trans hy)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root _ (by
    rw [Polynomial.degree_eq_natDegree hn,hd]; decide)
  obtain ⟨t,htn,he⟩ := h.main.equation
  have h₁ := (h.outside.outer (layer_border rfl h.main.second.ne 45) htn
    (by decide) he).2 (hx.trans hy) hx.ne' (by omega) ht u
  obtain ⟨hv,hh⟩ := outer_face (k := 20) h.left hx.ne' ht
  have h₂ := (h.inside.outer (layer_border h.inner.second
    (pow_ne_zero _ h.inner.monic.ne_zero) 15) h.inner.jn (by decide) h.inner.equation).2
    (by rw [dir_one]; omega) (by rw [dir_zero]; exact hx.ne') (by rw [dir_zero]; omega) hv u
  rw [hh] at h₂
  have hl := (rootMultiplicity_pos hn).mpr hu
  have hu' := (order_le_degree _ u).trans_eq hd
  exact ⟨u,full_multiplicity hn hd (by omega)⟩

theorem Pair.reduce (h : Pair z f J P Q) (ht : Level (dir 1 7) P 30) :
    ∃ U V, Pair z f J U V ∧ Level (dir 1 1) U 30 ∧ Level (dir 1 1) V 45 := by
  obtain ⟨U,V,hh,hp⟩ := lower (A := Pair z f J) (m := 30) (by decide) h
    (fun u hi h => h.shear u hi) (fun h => h.pure) (l := 7) (by decide) ht
  exact ⟨U,V,hh,hp,hh.main.guide (by decide) (by decide) hh.degree hp⟩

end J2.UnitGap

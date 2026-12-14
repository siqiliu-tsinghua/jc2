module

public import J2.TwoForty.InnerSeven
public import J2.TwoSeventy.Eight
public import J2.Path.SingleOrbit

/-! # The first residue at a sevenfold root across a gap of three -/

@[expose] public section
noncomputable section
namespace J2.TwoSeventy
open Polynomial Residue Poles TwoForty

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T L : Plane K} {z a : K} {A b M B m g u v l D c d : ℕ}
variable {i : ℕ} {f : Polynomial K} {J : K}

omit [CharZero K] [IsAlgClosed K] in
private theorem inside (h : Bound (mixed 3 1) P (↑(d*3:ℕ)))
    (s : Bound (mixed 6 1) P (↑(d*30:ℕ))) (a z : K) :
    Bound (dir (-1) 1) (center z (MvPolynomial.C a*
      reindex (mixed 3 1) (↑(d*3:ℕ)) 1 P)) (↑(d*9:ℕ)) := by
  apply Bound.subst _ (bound_x _ _) (bound_center (by decide) z)
  apply Bound.C_mul
  intro t ht
  obtain ⟨q,hq,rfl⟩ := reindex_hit ht
  have hl := s _ hq
  have ht := h _ hq
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hq)),wt_mixed]
  rw [wt_mixed] at hl ht
  omega

theorem early (hf : Face 3 5 3 2 9 P Q f J)
    (hr : f.rootMultiplicity z = 7)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 1)
    (hw : Piece P Q L T 27 300) (hi : i < 6) : entry T i 26 = 0 := by
  by_contra hn
  obtain ⟨t,k,U,V,hk,_,ht,hv,hu,he⟩ := hw.pole (by decide) (by omega : i < 300) hn
  rw [hf.first,order_pow hf.monic.ne_zero] at ht
  by_cases hz : t = z
  · subst t
    rw [hr] at ht
    subst k
    obtain ⟨W,Z,path,_,tie⟩ := (hf.chart hr (by decide)).forced (by decide +kernel)
      (by decide : Nat.Coprime 2 5) rfl
    exact he ((Value.shifts (show Value (center z P) (center z Q) (3*7) 300 i (entry V i 20)
      from ⟨U,V,hv,hu,rfl⟩) (by decide) path).early (by decide) tie.ap tie.bp
      tie.first tie.second (by omega) (by decide))
  have ht' := hl _ hz
  have ha := hv.weight hk hu (by omega : i+2*9 < 300) he (hf.source.centered t) (by omega)
  have := mul_nonpos_of_nonpos_of_nonneg (show (9:ℤ)+i-15 ≤ 0 by omega) (Int.natCast_nonneg k)
  norm_num at ha
  omega

omit [CharZero K] [IsAlgClosed K] in
private theorem gap (h : Bound (mixed 3 1) P (↑(d*3:ℕ)))
    (s : Bound (mixed 6 1) P (↑(d*30:ℕ))) (a : K) :
    let U := MvPolynomial.C a*reindex (mixed 6 1) (↑(d*30:ℕ)) 1 P
    Bound (inward 3 1) U (-((3:ℤ)*↑(d*9:ℕ))) ∧
    reindex (inward 3 1) (-((3:ℤ)*↑(d*9:ℕ))) 1 U =
      ramify 1 (MvPolynomial.C a*reindex (mixed 3 1) (↑(d*3:ℕ)) 1 P) := by
  obtain ⟨h₁,h₂⟩ := Bound.ramified_gap (u := 6) (v := 1) (w := 3) (d := 3) (m := d*9)
    s h (by ring) rfl
  refine ⟨h₁.C_mul _,?_⟩
  rw [reindex_C_mul,map_mul,ramify_C]
  exact congrArg (MvPolynomial.C a * ·) h₂

theorem first (g : Routed P Q H z 3 5 42 12 24 9 3 1 3 2 7
    ⟨42,6,[(⟨42,12,6,1,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,h⟩ := g.legs
  obtain ⟨L,l,s⟩ := h.head.realize
  have he : 12 = 9+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 5 54 42 12 24 9 6 1 3 30 5 at s
  obtain ⟨S,hh⟩ := g.centered.toNormal.horizontal_data
  have hp : Top (axis 1) P 36 := hh.minimal.horizontal hh.left
  have hq : Top (axis 1) Q 60 := hh.minimal.horizontal_right hh.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have hn := pow_ne_zero n hh.top_orders.1
  obtain ⟨hz,ho⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  let F := GD.unitLeading (col H)
  let U := MvPolynomial.C a*reindex (mixed 3 1) 9 1 P
  let V := MvPolynomial.C b*reindex (mixed 3 1) 15 1 Q
  have h₀ : InnerSeven (center (z^3) U) (center (z^3) V) (F.comp (X+C (z^3))) J := by
    refine ⟨hf.translate _,?_,?_,inside (d := 3) g.leading_left.bound s.first.bound a _,
      inside (d := 5) g.leading_right.bound s.second.bound b _⟩
    · rw [order_comp hf.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hz]
    intro t ht
    rw [order_comp hf.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C]
    exact ho _ (by simpa)
  obtain ⟨T,W,hw,ht,hs,hsrc,hx⟩ :=
    s.expansion hp hr ha hb (e := 66) rfl (N := 600) (by decide)
  have hv (i : ℕ) (hi : i ≤ 63) : Value (MvPolynomial.C a*reindex (mixed 6 1) 90 1 P)
      (MvPolynomial.C b*reindex (mixed 6 1) 150 1 Q) 27 600 i (entry W i 35) := by
    refine hw.select_zero ht (by decide) (by decide) (by omega) hsrc ?_
    intro t hne _
    have hm : (border T).rootMultiplicity t ≤ 9 := hs t hne
    constructor
    · omega
    have := mul_le_mul_of_nonneg_right (show (↑(3*30:ℕ):ℤ)+i-↑(5*30:ℕ) ≤ 3 by omega)
      (Int.natCast_nonneg ((border T).rootMultiplicity t))
    omega
  obtain ⟨h₁,h₂⟩ := gap (d := 3) g.leading_left.bound s.first.bound a
  obtain ⟨h₃,h₄⟩ := gap (d := 5) g.leading_right.bound s.second.bound b
  have hU : (border U).Monic := by rw [show border U = F^3 from hf.first]; exact hf.monic.pow _
  have hd : (border U).natDegree = 27 := by
    rw [show border U = F^3 from hf.first,natDegree_pow,hf.degree]
  have h₅ : X^63 ∣ slice W 35 := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    exact (hv i hi.le).below (by decide) (by decide : 0 < 3) (by decide : 0 < 1)
      (by decide : 6 ≤ 300) h₁ h₃ h₂ h₄ (by omega) (by decide) hU hd
      (fun _ _ g j hj => early hf hz ho g hj)
  have h₆ : (slice W 35).coeff 63 ≠ 0 := by
    rw [slice_coeff]
    have hu := (hv 63 le_rfl).next (by decide) (by decide : 0 < 3) (by decide : 0 < 1) h₁ h₃
      (j := 1*6) (M := 1*300) rfl (by decide)
    erw [h₂,h₄] at hu
    obtain ⟨B,Z,hw,_,he⟩ := hu.unramify (by decide) (by decide) (by decide) hU hd
    exact h₀.pole ⟨_,_,hw.shift _,(shift_entry hw.low (by decide) _ 6).trans he⟩
  obtain ⟨h₇,h₈⟩ := hx.ramified_order (by decide) (mul_ne_zero hn hh.top_orders.1)
    (by decide : 63 < 600) h₅ h₆
  exact hh.single_strict (hh.only_center g.centered (by decide)) hr hn h₇
    (k := 3) (by omega) (by decide) (by decide)

end J2.TwoSeventy

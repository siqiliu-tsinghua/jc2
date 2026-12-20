module

public import J2.FourHundred.FifteenThreeLight
public import J2.TwoRoots.Bracket
public import J2.Local.Change
public import J2.Cluster.Focus

/-! # No common double point at weights 15 and 25 with source 38 -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}


omit [IsAlgClosed K] in
theorem partner (hp : Starts P 6) (hq : Starts Q 10)
    (hj : localJac 15 25 P Q = MvPolynomial.C J*x K^38) (hn : J ≠ 0)
    (h : Bound (inward 5 2) P (-30)) : Bound (inward 5 2) Q (-50) := by
  obtain ⟨A,g,hg⟩ := layer_exists 5 2 25 hq.nonzero
  have ha : A ≤ 0 := by
    by_contra! hpos
    have e : localJac (↑(15:ℕ)) (↑(25:ℕ)) P Q = x K^38*MvPolynomial.C J :=
      hj.trans (mul_comm _ _)
    have hl := GD.unit_layer (by decide : 0 < 5) (by decide : 0 < 2)
      (by simpa using hn : (border (MvPolynomial.C J)).eval 0 ≠ 0) e
    have hf : Layer 5 2 15 P 0 (col (front P 6 5 2)) := layer_of_top (hp.top h) 15
    have hh := hf.rel hg hl (by norm_num; omega)
    unfold RowRel at hh
    rw [Int.cast_zero,zero_mul,zero_mul,eq_comm,mul_eq_zero] at hh
    have hd : (col (front P 6 5 2)).natDegree = 6 := by
      change (profile 1 (face (inward 5 2) (-30) P)).natDegree = 6
      rw [← h.border_reindex 1]
      exact hp.column_degree (by decide : 0 < 5) (by decide : 0 < 2) h
    exact hh.elim (mul_ne_zero (Int.cast_ne_zero.mpr hpos.ne') (hg.ne (by decide)))
      (mt Polynomial.derivative_eq_zero.mp (by rw [hd]; decide))
  exact hg.top.bound.mono (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem even (h : Bound (inward 5 2) P (-((5:ℤ)*(2*m:ℕ)))) :
    (border (focus 5 2 (2*m) P)).coeff 1 = 0 := by
  rw [← coeffX_zero,coeffX_coeff]
  by_contra hn
  unfold focus at hn
  obtain ⟨d,hd,he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
  have hw := h d hd
  rw [idx_eq_iff,wt_inward] at he
  rw [wt_inward] at hw
  push_cast at he hw
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem first_row (hp : (border P).coeff 1 = 0) (hq : (border Q).coeff 1 = 0)
    (hj : localJac 0 0 P Q = MvPolynomial.C J*x K^1) : J = 0 := by
  rw [mul_comm,← vertical_C] at hj
  have he := congrArg (fun Z => coeffX Z 1) hj
  simp only [coeffX_x_vertical] at he
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,
    Finset.sum_range_zero,coeffX_dy,coeffX_radial] at he
  norm_num at he
  have hh := congrArg (fun f => Polynomial.coeff f 0) he
  norm_num [mul_coeff_zero,coeff_derivative,hp,hq] at hh
  exact hh.symm

omit [CharZero K] [IsAlgClosed K] in
theorem paired (path : Shifts 1 1 15 6 P R U S)
    (hj : localJac 15 25 P Q = MvPolynomial.C J*x K^38) :
    ∃ V, border V = border Q ∧ localJac 15 25 U V = MvPolynomial.C J*x K^38 := by
  induction path with
  | refl => exact ⟨Q,rfl,hj⟩
  | @push _ _ _ i w _ t _ _ _ ih =>
    obtain ⟨V,hv,e⟩ := ih
    refine ⟨subst (x K) (shiftY i w) V,?_,?_⟩
    · simp [border_subst,shiftY,t.ap.ne',hv]
    rw [localJac_subst_y,e,map_mul,subst_C,map_pow,subst_x]
    simp [shiftY,x,y]

theorem no_double (hp : Starts P 6) (hq : Starts Q 10)
    (hj : localJac 15 25 P Q = MvPolynomial.C J*x K^38) (hn : J ≠ 0) : False := by
  obtain ⟨U,path,hu,h⟩ := max_depth hp hq hj hn
  obtain ⟨V,hv,e⟩ := paired path hj
  have g := partner hu ⟨by rw [hv]; exact hq.ne,by rw [hv]; exact hq.ord⟩ e hn h
  have hr := inward_source h g e
  have h₀ := first_row (even (m:=3) h) (even (m:=5) g) hr
  exact mul_ne_zero (by norm_num : ((2:ℤ):K) ≠ 0) hn h₀

end J2.FourHundred.FifteenThree

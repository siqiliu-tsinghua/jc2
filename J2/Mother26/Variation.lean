module

public import J2.Mother26.Clock
public import J2.GD.QuadraticVariation
public import J2.Residue.NextAmplitude
public import J2.TwoRoots.Bracket

/-! # The first variation at either elevenfold center

At the center normalized to one the leading terms of the first two
rows of the small polynomial determine the quadratic coefficient. -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial Residue Cluster GD

variable {K : Type*} [Field K] {P Q : Plane K} {f g A B a b : K[X]}
    {J L u m z w v α c : K}

def fieldPoly (v α : K) := C v+C α*X^2

structure Variation (P Q : Plane K) (z v α c : K) : Prop where
  link : 21*α = 7+4*z
  small : 2*coeffX P 1 =
    2*fieldPoly v α*derivative (border P)-derivative (fieldPoly v α)*border P
  large : 4*coeffX Q 1 =
    4*fieldPoly v α*derivative (border Q)-3*derivative (fieldPoly v α)*border Q-2*C c*border P

private theorem row_bound (hp : Bound (inward 1 2) P (-22)) :
    (coeffX (focus 1 2 22 P) 1).natDegree ≤ 23 ∧
    (coeffX (focus 1 2 22 P) 1).coeff 22 = 0 ∧
    (coeffX (focus 1 2 22 P) 1).coeff 23 = (border P).coeff 23 := by
  have h (i : ℕ) : (coeffX (focus 1 2 22 P) 1).coeff i = entry (zoom 1 2 P) (1+22) i := by
    rw [coeffX_coeff,zoom_eq (m := 22) (a := 1) (b := 2) hp,entry_pad]
    rfl
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [h,← slice_coeff,slice_zoom]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)
  rw [h,h,← show 2*0+1*23 = 1+22 from rfl,entry_zoom 1 (by decide : 0 < 2),border_coeff]
  exact ⟨entry_zoom_zero _ (by decide : 0 < 2) (by decide),rfl⟩

private theorem column_ratio (h : Mother g m z w) :
    ((g^2).comp (X+C 1)).coeff 23 = (7+4*z)*((g^2).comp (X+C 1)).coeff 22 := by
  let t : K[X] := X*(X+2)
  let R := (X+2)^22*(tail m z w t)^2
  have hh : (g^2).comp (X+C 1) = X^22*R := by
    rw [h.column,pow_comp,mul_comp,pow_comp,sub_comp,pow_comp,X_comp,one_comp,
      show (X+C (1:K))^2-1 = t by unfold t; rw [map_one]; ring]
    rw [tail,mul_comp,add_comp,add_comp,mul_comp,mul_comp,pow_comp,sub_comp,pow_comp,
      X_comp,one_comp,C_comp,C_comp,C_comp]
    rw [show (X+C (1:K))^2-1 = t by unfold t; rw [map_one]; ring]
    unfold R tail
    rw [mul_pow,← pow_mul]
    change t^22*_ = _
    rw [show t = X*(X+2) from rfl,mul_pow,mul_assoc]
  norm_num only [hh,coeff_X_pow_mul']
  have hd : R.coeff 1 = (derivative R).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]; simp
  rw [hd,coeff_zero_eq_eval_zero]
  norm_num [R,tail,t,derivative_mul,derivative_pow,map_ofNat]
  ring

variable [CharZero K]

private theorem peak (h : Terminal 2 3 11 2 27 A B f g u L)
    (ha : a.coeff 22 = 0) (hb : a.coeff 23 = (7+4*z)*A.coeff 22)
    (hh : 2*a = 2*(C v+C c*X+C α*X^2)*derivative A-
      derivative (C v+C c*X+C α*X^2)*A) : c = 0 ∧ 21*α = 7+4*z := by
  have h₂₁ : A.coeff 21 = 0 := h.first _ (by decide) (by decide)
  have h₂₂ : A.coeff 22 ≠ 0 := h.leadA.trans_ne (pow_ne_zero _ h.unit)
  have h₂₃ : A.coeff 23 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [h.da]; decide)
  have h₂₄ : A.coeff 24 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [h.da]; decide)
  have h₁ := congrArg (fun T : K[X] => T.coeff 22) hh
  have h₂ := congrArg (fun T : K[X] => T.coeff 23) hh
  simp only [map_add,derivative_mul,derivative_C,derivative_pow,derivative_X,
    zero_mul,zero_add,mul_one,add_mul,mul_add,mul_assoc,coeff_add,coeff_sub,
    coeff_ofNat_mul,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul',coeff_derivative] at h₁ h₂
  norm_num [map_ofNat,h₂₁,h₂₃,h₂₄,ha,hb,coeff_C_mul,coeff_X_mul,coeff_ofNat_mul,
    mul_assoc] at h₁ h₂
  constructor
  · apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (43:K) ≠ 0) h₂₂)
    linear_combination -h₁
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) h₂₂)
  linear_combination -h₂

omit [CharZero K] in
private theorem first_eq (h : localJac 2 3 P Q = x K^0*vertical (C L)) :
    coeffX P 1*derivative (border Q)-3*derivative (coeffX P 1)*border Q+
      2*border P*derivative (coeffX Q 1)-2*derivative (border P)*coeffX Q 1 = 0 := by
  have hx := congrArg (fun U => coeffX U 1) h
  rw [coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num at hx
  linear_combination hx

private theorem variation (t : Terminal 2 3 11 2 27 (border P) (border Q) f g u L)
    (hn : L ≠ 0) (hj : localJac 2 3 P Q = x K^0*vertical (C L))
    (hd : (coeffX P 1).natDegree ≤ 23)
    (hz : (coeffX P 1).coeff 22 = 0)
    (he : (coeffX P 1).coeff 23 = (7+4*z)*(border P).coeff 22) :
    ∃ v α c, Variation P Q z v α c := by
  obtain ⟨W,c,hw,ha,hb⟩ := consecutive_variation (m := 2) (A := border P) (B := border Q)
    (a := coeffX P 1) (b := coeffX Q 1) (L := L) (by rw [t.da]; decide)
    (by norm_num; exact t.eqn) hn (by norm_num; exact first_eq hj) (by rw [t.da]; exact hd)
  norm_num at hb
  obtain ⟨v,r,α,rfl⟩ : ∃ v r α, W = C v+C r*X+C α*X^2 := by
    refine ⟨W.coeff 0,W.coeff 1,W.coeff 2,?_⟩
    simpa [Finset.sum_range_succ] using W.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  obtain ⟨rfl,hl⟩ := peak t hz he ha
  rw [map_zero,zero_mul,add_zero] at ha hb
  exact ⟨v,α,c,hl,ha,hb⟩

theorem Pair.variation [IsAlgClosed K] (h : Pair P Q g 1 J) (hm : Mother g m z w) :
    let U := focus 1 2 22 (center 1 P)
    let V := focus 1 2 33 (center 1 Q)
    ∃ A B u v α c, Terminal 2 3 11 2 27 (border U) (border V) A B u (2*J) ∧
      Variation U V z v α c := by
  have t := h.terminal (t := 1) rfl
  obtain ⟨R,hr,_⟩ := order_factor h.monic.ne_zero 1
  rw [h.roots _ rfl] at hr
  have hL : 2*J ≠ 0 := mul_ne_zero (by norm_num) h.jn
  have ht := t.endForm (h.chart (h.roots 1 rfl) (by decide)) .refl h.first h.second
    (h.centered 1) hr (d := 1) rfl (by decide) rfl
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at ht
  obtain ⟨A,B,hh⟩ := ht.compress (q := 27) hL (by decide) (by decide) (by decide) rfl
  have hj : localJac 2 3 (focus 1 2 22 (center 1 P)) (focus 1 2 33 (center 1 Q)) =
      x K^0*vertical (C (2*J)) := by
    have hs := inward_source t.first t.second (h.centered 1)
    norm_num [focus] at hs ⊢
    exact hs
  obtain ⟨hd,hz,he⟩ := row_bound t.first
  have he' : (coeffX (focus 1 2 22 (center 1 P)) 1).coeff 23 =
      (7+4*z)*(border (focus 1 2 22 (center 1 P))).coeff 22 := by
    change _ = _*(initialCol (center 1 P) 1 2 (2*11)).coeff (2*11)
    rw [he,t.first.initial_top t.bp,border_center,h.first]
    exact column_ratio hm
  obtain ⟨v,α,c,hv⟩ := Mother26.variation hh hL hj hd hz he'
  exact ⟨A,B,_,v,α,c,hh,hv⟩

end J2.Mother26

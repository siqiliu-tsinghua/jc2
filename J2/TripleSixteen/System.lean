module

public import J2.TripleSixteen.Spectrum
public import J2.Good.Primitive

/-! # Centered monic equations, including the primitive of the clock -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial GD.Triples

variable {K : Type*} [Field K] {A H L D T : K[X]} {J c b u : K} {n h l d t : ℕ}

/-- Center the quartic at the average of its roots. In the quintic
case the light linear factor is already centered. -/
structure System (n h l d : ℕ) (A H L D : K[X]) : Prop where
  ma : A.Monic
  mh : H.Monic
  ml : L.Monic
  md : D.Monic
  da : A.natDegree = n
  dh : H.natDegree = h
  dl : L.natDegree = l
  dd : D.natDegree = d
  ca : n = 4 → A.coeff 3 = 0
  ch : n = 5 → H.coeff 0 = 0
  clock : ∃ c : K, Relation A H L c
  extra : A*derivative D-5*derivative A*D = -(11:K[X])*L^3

def Signed (A H T : K[X]) (J : K) := A ∣ equation J (color A H T)

def Visible (A H L D : K[X]) : Prop :=
  A ≠ X^A.natDegree ∨ H ≠ X^H.natDegree ∨ L ≠ X^L.natDegree ∨ D ≠ X^D.natDegree

variable [CharZero K]

theorem Mother.extra (r : Mother n A H L c) :
    ∃ D : K[X], D.Monic ∧ D.natDegree+11 = 5*n ∧
      A*derivative D-5*derivative A*D = -(11:K[X])*L^3 := by
  obtain ⟨D,hd,he⟩ := r.primitive
  have ht : GD.theta 1 5 D A = X*L^3 := by
    rw [GD.theta_eq,← he]
    push_cast
    ring
  have hh := GD.theta_top 1 5 D A
  have hu : D.natDegree+A.natDegree = 3*L.natDegree+1 := by
    have := r.dl
    have := r.da
    omega
  rw [ht,hu,coeff_X_mul,← natDegree_pow,coeff_natDegree,(r.ml.pow 3).leadingCoeff,
    r.ma.leadingCoeff,Nat.cast_one,one_mul,mul_one,r.da] at hh
  have hd' : (D.natDegree:K)-5*n = -11 := by
    have hx : (D.natDegree:K)+11 = 5*n := by exact_mod_cast hd
    linear_combination hx
  rw [Nat.cast_ofNat,hd'] at hh
  have hz : (-11:K) ≠ 0 := by norm_num
  refine ⟨C (-11:K)*D,?_,by rwa [natDegree_C_mul hz],?_⟩
  · rw [Monic,leadingCoeff_mul,leadingCoeff_C]
    exact hh.symm
  rw [derivative_C_mul,map_neg,map_ofNat,← he]
  ring

omit [CharZero K] in
theorem shift_d (b : K) (F : K[X]) :
    derivative (F.comp (X+C b)) = (derivative F).comp (X+C b) := by
  simp [derivative_comp,derivative_add]

omit [CharZero K] in
theorem shift_monic (b : K) (hF : A.Monic) : (A.comp (X+C b)).Monic := by
  rw [← taylor_apply,Monic,leadingCoeff_taylor,hF.leadingCoeff]

omit [CharZero K] in
theorem shift_deg (b : K) (F : K[X]) : (F.comp (X+C b)).natDegree = F.natDegree := by
  rw [← taylor_apply,natDegree_taylor]

theorem center_four (hA : A.Monic) (hd : A.natDegree = 4) :
    (A.comp (X+C (-(A.coeff 3)/4))).coeff 3 = 0 := by
  let z := -(A.coeff 3)/4
  have hh : A = ∑ i ∈ Finset.range 5, C (A.coeff i)*X^i :=
    A.as_sum_range_C_mul_X_pow' (by omega)
  have ht : A.coeff 4 = 1 := by rw [← hd,coeff_natDegree,hA.leadingCoeff]
  change (A.comp (X+C z)).coeff 3 = 0
  conv_lhs => arg 1; arg 1; rw [hh]
  simp [Finset.sum_range_succ,add_comp,mul_comp,pow_comp,coeff_X_add_C_pow,
    coeff_C_mul,coeff_X,ht,Nat.choose,z]

omit [CharZero K] in
theorem visible (hr : Relation A H L c) (hc : c ≠ 0) (ha : 0 < A.natDegree)
    (hh : 0 < H.natDegree) (D : K[X]) : Visible A H L D := by
  by_contra! he
  unfold Visible at he
  push Not at he
  have ha' : A.eval 0 = 0 := by
    conv_lhs => arg 2; rw [he.1]
    simp [ha.ne']
  have hh' : H.eval 0 = 0 := by
    conv_lhs => arg 2; rw [he.2.1]
    simp [hh.ne']
  have ht := congrArg (eval 0) hr
  simp [ha',hh',hc.symm] at ht

theorem Model.setup (r : Model n A H L T c J) :
    ∃ A H L D T : K[X], System n (16-3*n) (2*n-4) (5*n-11) A H L D ∧
      Visible A H L D ∧ T ≠ 0 ∧ T.natDegree+3 < n ∧ Signed A H T J := by
  obtain ⟨D,hD,dd,he⟩ := r.extra
  let b := if n = 4 then -(A.coeff 3)/4 else 0
  let shift (p : K[X]) := p.comp (X+C b)
  have hr : Relation (shift A) (shift H) (shift L) c := by
    have hh := r.clock
    unfold Relation at hh ⊢
    simpa only [shift,shift_d,sub_comp,mul_comp,ofNat_comp,Nat.cast_ofNat,C_comp] using
      congrArg shift hh
  have da := r.da
  have dh := r.dh
  have dl := r.dl
  refine ⟨shift A,shift H,shift L,shift D,shift T,
    ⟨shift_monic b r.ma,shift_monic b r.mh,shift_monic b r.ml,shift_monic b hD,
    (shift_deg b _).trans da,(shift_deg b _).trans (by omega),(shift_deg b _).trans (by omega),
    (shift_deg b _).trans (by omega),?_,?_,⟨c,hr⟩,?_⟩,
    visible hr r.cn (by simp only [shift,shift_deg]; omega)
      (by simp only [shift,shift_deg]; omega) _,?_,?_,?_⟩
  · intro h
    simpa only [shift,b,h,ite_true] using center_four r.ma (da.trans h)
  · intro h
    simpa [shift,b,h,coeff_zero_eq_eval_zero] using r.simple
  · simpa only [shift,shift_d,sub_comp,mul_comp,ofNat_comp,Nat.cast_ofNat,neg_comp,pow_comp] using
      congrArg shift he
  · exact mt comp_X_add_C_eq_zero_iff.mp r.tn
  · simpa only [shift,shift_deg] using r.td
  obtain ⟨B,hB⟩ := r.angle
  refine ⟨shift B,?_⟩
  simpa only [shift,equation,color,shift_d,pow_comp,add_comp,mul_comp,ofNat_comp,Nat.cast_ofNat,C_comp] using
    congrArg shift hB

end J2.TripleSixteen

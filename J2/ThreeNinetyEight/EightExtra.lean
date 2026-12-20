module

public import J2.ExtraOctuple.Data
import J2.RationalMinors.Regular
import J2.Transfer.Return
import J2.ThreeEightyNine.EightBox
import J2.Eightfold.Full

/-! # The leading minors in the presence of a horizontal triple root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.Extra
open Polynomial Residue Poles Minors Octuple RationalMinors ExtraOctuple

variable {K : Type*} [Field K]
    {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}

/-- The degree-396 configuration in the original Keller coordinates,
scaled so the distinguished face has monic base. -/
structure Input (P Q : Plane K) (f : K[X]) (J : K) : Prop where
  keller : Keller P Q
  first : Bound (axis 1) P 66
  second : Bound (axis 1) Q 99
  infinity : Bound (dir 1 1) P 264
  infinity' : Bound (dir 1 1) Q 396
  upper : Bound (dir (-1) 3) P 6
  upper' : Bound (dir (-1) 3) Q 9
  top : slice P 66 ≠ 0
  degree : (slice P 66).natDegree = 198
  heavy : (slice P 66).rootMultiplicity 0 = 192
  origin : ∃ c : K, c ≠ 0 ∧ border (atInfinity 264 P) = C c*X^66
  partner : Starts (atInfinity 396 Q) 99
  face : Face 2 3 3 2 33 (left P) (right Q) f J

theorem Input.unit (t : Input P Q f J) : (slice (left P) 66).eval 0 = 1 := by
  rw [slice_border,t.face.first,← show (f^2).natDegree = 66 by
    rw [natDegree_pow,t.face.degree],coeff_natDegree]
  exact (t.face.monic.pow _).leadingCoeff

theorem Input.light (t : Input P Q f J) {z : K} (hz : z ≠ 0) :
    (slice P 66).rootMultiplicity z ≤ 6 := by
  have he := Cover.two_orders t.top hz
  rw [t.degree,t.heavy] at he
  omega

variable [CharZero K]

theorem input (h : Routed P Q H z 2 3 99 33 96 33 3 1 3 2 8 ⟨96,3,[]⟩) :
    ∃ a b J : K, a ≠ 0 ∧ b ≠ 0 ∧
      Input (MvPolynomial.C a*P) (MvPolynomial.C b*Q) (GD.unitLeading (col H)) J := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h.toBranch
  have he : J2.mixed 3 1 = dir (-1) 3 := by funext i; fin_cases i <;> simp
  obtain ⟨T,ht⟩ := h.centered.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := ht.top_orders
  have hp : Bound (J2.mixed 3 1) P 6 := h.leading_left.bound
  have hq : Bound (J2.mixed 3 1) Q 9 := h.leading_right.bound
  rw [he] at hp hq
  have hl : (slice P 66).rootMultiplicity 0 = 192 := by
    have hu : (row T).rootMultiplicity 0 = 96 := ht.order_zero h.centered
    exact (ho 0).trans (by rw [hu])
  have hne : slice P 66 ≠ 0 := hn
  refine ⟨a,b,J,ha,hb,?_,(ht.minimal.horizontal ht.left).bound.C_mul a,
    (ht.minimal.horizontal_right ht.right).bound.C_mul b,
    (total_bound h.degrees.left).C_mul a,(total_bound h.degrees.right).C_mul b,
    hp.C_mul a,hq.C_mul b,?_,?_,?_,ExtraOctuple.mono ht.left h.degrees.left ha,?_,?_⟩
  · obtain ⟨c,hc,hj⟩ := h.minimal.keller
    exact ⟨a*(b*c),mul_ne_zero ha (mul_ne_zero hb hc),
      by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  · rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hne
  · rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hne,natDegree_C,zero_add]
    exact hd
  · rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hne),
      rootMultiplicity_C,zero_add,hl]
  · obtain ⟨c,hc,he⟩ := ExtraOctuple.mono ht.right h.degrees.right hb
    refine ⟨by rw [he]; exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero),?_⟩
    rw [he,natTrailingDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero),
      natTrailingDegree_C,natTrailingDegree_X_pow,zero_add]
  unfold left right
  rw [reindex_C_mul,reindex_C_mul,← he]
  exact hf

variable [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem Input.reverse (t : Input P Q f J) :
    ∃ a : K, a ≠ 0 ∧ localJac 264 396 (atInfinity 264 P) (atInfinity 396 Q) =
      MvPolynomial.C a*x K^658 := by
  obtain ⟨a,ha,hj⟩ := t.keller
  have hw : J2.mixed 1 (-1) = dir 1 1 := by funext i; fin_cases i <;> simp
  have hp : Bound (J2.mixed 1 (-1)) P 264 := hw.symm ▸ t.infinity
  have hq : Bound (J2.mixed 1 (-1)) Q 396 := hw.symm ▸ t.infinity'
  have he := column_source hp hq hj
  rw [Int.cast_neg,Int.cast_one,neg_neg,one_mul,hw] at he
  exact ⟨a,ha,he⟩

theorem Input.irregular (t : Input P Q f J) (hz : f.rootMultiplicity z = 8)
    (low : ∀ x, f.rootMultiplicity x ≤ 1 ∨ f.rootMultiplicity x = 8) :
    ¬ RegularAt (atInfinity 264 P) 66 4 := by
  intro hr
  have hw : J2.mixed (↑(3:ℕ)) 1 = dir (-1) 3 := by funext i; fin_cases i <;> simp
  obtain ⟨p,hp,h₁,h₂⟩ := return_pair t.keller t.infinity t.infinity' t.first t.top
    (by rw [t.degree]) (by decide) (l := 3) (by decide) rfl hr
    (R := 6) (S := 9) (by rw [hw]; exact t.upper) (by rw [hw]; exact t.upper')
  rw [hw] at h₁ h₂
  have hm : Eightfold.Many 33 (center z (J2.translateY p (left P)))
      (center z (J2.translateY p (right Q))) (f.comp (X+C z)) J := by
    refine ⟨(t.face.move hp).translate z,?_,?_⟩
    · rw [order_comp t.face.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hz]
    intro x
    rw [order_comp t.face.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
    exact low _
  have hx := Eightfold.center_bound h₁ z
  have hy : Bound (axis 1) (center z (J2.translateY p (left P))) 66 :=
    shift_bound ((reindex_y _ t.first).translateY p) _
  refine ThreeEightyNine.Eights.no_box_of_slice hm hx (Eightfold.center_bound h₂ z) ?_
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [slice_coeff,NinetyNine.Eight.revX_entry (n := 6) hx (by decide)]
  by_contra he
  have hd := hy _ (MvPolynomial.mem_support_iff.mpr he)
  norm_num [wt_idx,axis] at hd
  omega

theorem Input.strict (t : Input P Q f J) (hz : f.rootMultiplicity z = 8)
    (low : ∀ x, f.rootMultiplicity x ≤ 1 ∨ f.rootMultiplicity x = 8)
    (hh : 1 ≤ h) (hh' : h ≤ 2) (g : Minors.Table (atInfinity 264 P) (atInfinity 396 Q) B 66 5000 1 M)
    (hb : border (atInfinity 264 P) = C ((slice (atInfinity 264 P) 66).eval 0)*border B)
    (hi : (principal M h).det.coeff i ≠ 0) (he : (i:ℤ) ≤ h*(396-264)+h*h*1+3*h*h) : False := by
  obtain ⟨c,hc,hc'⟩ := t.origin
  rw [slice_border,hc',coeff_C_mul,coeff_X_pow_self,mul_one] at hb
  have heq : border B = X^66 := (mul_left_cancel₀ (C_ne_zero.mpr hc) hb).symm
  obtain ⟨a,ha,hj⟩ := t.reverse
  apply t.irregular hz low
  exact RationalMinors.regular g (by decide) hh hh' (⟨49,rfl⟩ : Odd 99)
    heq t.partner (by decide : 0 < 4) rfl rfl (by decide) hj ha (c := 2) (by decide)
    rfl (by interval_cases h <;> norm_num at he ⊢ <;> omega) hi
    (by interval_cases h <;> norm_num at he ⊢ <;> omega)

theorem Input.vanish (t : Input P Q f J) (hz : f.rootMultiplicity z = 8)
    (low : ∀ x, f.rootMultiplicity x ≤ 1 ∨ f.rootMultiplicity x = 8) (hh : 1 ≤ h) (hh' : h ≤ 2)
    (hl : ∀ {B L}, Minors.Table (left P) (right Q) B 66 30 1 L →
      border B = border (left P) →
      X^(3*h) ∣ (principal L h).det ∧ (principal L h).det.coeff (3*h) ≠ 0) : False := by
  obtain ⟨A,M,ha,ht⟩ := RationalMinors.rows (m := 66) (Q := Q) t.first (by decide) t.top 1
  have hd := mul_ne_zero ha t.top
  obtain ⟨hn,ho⟩ := ht.origin (b := 3) (r := 6) (s := 9) t.first (by decide) t.upper t.upper' t.unit hd hh' hl
  have he : h*(A*slice P 66).natDegree ≤ (principal M h).det.natDegree+3*h*h := by
    apply RationalMinors.single hd hn
    · interval_cases h <;> norm_num at ho ⊢ <;> omega
    intro v hv
    have hm := t.light hv
    have hf := ht.finite t.keller t.first hd hh' hn (hm.trans_lt (by decide))
    interval_cases h <;> norm_num at hf ⊢ <;> omega
  have hv : (slice (atInfinity 264 P) 66).eval 0 ≠ 0 := by
    obtain ⟨c,hc,hc'⟩ := t.origin
    rw [slice_border,hc',coeff_C_mul,coeff_X_pow_self,mul_one]
    exact hc
  obtain ⟨B,L,i,hL,hb,hi,hle⟩ := ht.reverse t.first (by decide) t.infinity t.infinity' hv
    hd hh' hn he 5000
  exact t.strict hz low hh hh' hL hb hi (by norm_num at hle ⊢; exact hle)

end J2.ThreeNinetyEight.Extra

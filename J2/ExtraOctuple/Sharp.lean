module

public import J2.ExtraOctuple.Data
public import J2.RationalMinors.Regular
public import J2.Transfer.Return
public import J2.Octuple.Finish

/-! # The first two principal minors must miss their highest possible poles -/

@[expose] public section
noncomputable section
namespace J2.ExtraOctuple
open Polynomial Residue Poles Minors Octuple RationalMinors

variable {K : Type*} [Field K] {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem Input.reverse (t : Input P Q f J) :
    ∃ a : K, a ≠ 0 ∧ localJac 216 324 (atInfinity 216 P) (atInfinity 324 Q) =
      MvPolynomial.C a*x K^538 := by
  obtain ⟨a,ha,hj⟩ := t.keller
  have hw : J2.mixed 1 (-1) = dir 1 1 := by funext i; fin_cases i <;> simp
  have hp : Bound (J2.mixed 1 (-1)) P 216 := hw.symm ▸ t.infinity
  have hq : Bound (J2.mixed 1 (-1)) Q 324 := hw.symm ▸ t.infinity'
  have he := column_source hp hq hj
  rw [Int.cast_neg,Int.cast_one,neg_neg,one_mul,hw] at he
  exact ⟨a,ha,he⟩

theorem Input.irregular (t : Input P Q f J) (s : Trio f z w u) :
    ¬ RegularAt (atInfinity 216 P) 54 4 := by
  intro hr
  have hw : J2.mixed (↑(3:ℕ)) 1 = dir (-1) 3 := by funext i; fin_cases i <;> simp
  obtain ⟨p,hp,h₁,h₂⟩ := return_pair t.keller t.infinity t.infinity' t.first t.top
    (by rw [t.degree]) (by decide) (l := 3) (by decide) rfl hr
    (R := 6) (S := 9) (by rw [hw]; exact t.upper) (by rw [hw]; exact t.upper')
  rw [hw] at h₁ h₂
  exact exclude_box (t.face.move hp) s h₁ h₂

theorem Input.strict (t : Input P Q f J) (s : Trio f z w u)
    (hh : 1 ≤ h) (hh' : h ≤ 2) (g : Minors.Table (atInfinity 216 P) (atInfinity 324 Q) B 54 5000 1 M)
    (hb : border (atInfinity 216 P) = C ((slice (atInfinity 216 P) 54).eval 0)*border B)
    (hi : (principal M h).det.coeff i ≠ 0) (he : (i:ℤ) ≤ h*(324-216)+h*h*1+3*h*h) : False := by
  obtain ⟨c,hc,hc'⟩ := t.origin
  rw [slice_border,hc',coeff_C_mul,coeff_X_pow_self,mul_one] at hb
  have heq : border B = X^54 := (mul_left_cancel₀ (C_ne_zero.mpr hc) hb).symm
  obtain ⟨a,ha,hj⟩ := t.reverse
  apply t.irregular s
  exact RationalMinors.regular g (by decide) hh hh' (⟨40,rfl⟩ : Odd 81)
    heq t.partner (by decide : 0 < 4) rfl rfl (by decide) hj ha (c := 2) (by decide)
    rfl (by interval_cases h <;> norm_num at he ⊢ <;> omega) hi
    (by interval_cases h <;> norm_num at he ⊢ <;> omega)

theorem Input.vanish (t : Input P Q f J) (s : Trio f z w u) (hh : 1 ≤ h) (hh' : h ≤ 2)
    (hl : ∀ {B L}, Minors.Table (left P) (right Q) B 54 30 1 L →
      border B = border (left P) →
      X^(3*h) ∣ (principal L h).det ∧ (principal L h).det.coeff (3*h) ≠ 0) : False := by
  obtain ⟨A,M,ha,ht⟩ := RationalMinors.rows (m := 54) (Q := Q) t.first (by decide) t.top 1
  have hd := mul_ne_zero ha t.top
  obtain ⟨hn,ho⟩ := ht.origin (b := 3) (r := 6) (s := 9) t.first (by decide) t.upper t.upper' t.unit hd hh' hl
  have he : h*(A*slice P 54).natDegree ≤ (principal M h).det.natDegree+3*h*h := by
    apply RationalMinors.single hd hn
    · interval_cases h <;> norm_num at ho ⊢ <;> omega
    intro v hv
    have hm := t.light hv
    have hf := ht.finite t.keller t.first hd hh' hn (hm.trans_lt (by decide))
    interval_cases h <;> norm_num at hf ⊢ <;> omega
  have hv : (slice (atInfinity 216 P) 54).eval 0 ≠ 0 := by
    obtain ⟨c,hc,hc'⟩ := t.origin
    rw [slice_border,hc',coeff_C_mul,coeff_X_pow_self,mul_one]
    exact hc
  obtain ⟨B,L,i,hL,hb,hi,hle⟩ := ht.reverse t.first (by decide) t.infinity t.infinity' hv
    hd hh' hn he 5000
  exact t.strict s hh hh' hL hb hi (by norm_num at hle ⊢; exact hle)

end J2.ExtraOctuple

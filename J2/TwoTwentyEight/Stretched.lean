module

public import J2.TwoTwentyEight.SevenVariation
public import J2.Residue.FirstVariation

/-! # The two polynomial remainders after stretching the clearing relation -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Residue

variable {K : Type*} [Field K] {P Q Z : Plane K} {J m u v w c : K}
    {d i j k : ℕ} {A B a b H F G : Polynomial K} {S T : Plane K} {ε z : K}

theorem line_monomial (hp : Bound (inward 1 2) (vertical A) (-(d:ℤ))) (i : ℕ) :
    line d i (vertical A) = C (A.coeff (i+d))*X^(i+d) := by
  ext j
  rw [coeff_C_mul_X_pow]
  by_cases he : j = i+d
  · subst j
    rw [line_entry hp (k := 0) (by omega),← coeffX_coeff,coeffX_vertical]
    simp
  rw [ite_eq_right (by omega)]
  by_cases hv : i+d ≡ 1*j [MOD 2]
  · unfold Nat.ModEq at hv
    rcases lt_or_ge (i+d) j with hl|hl
    · exact coeff_eq_zero_of_natDegree_lt ((line_le hp i).trans_lt hl)
    rw [line_entry hp (k := (i+d-j)/2) (by omega),← coeffX_coeff,coeffX_vertical,
      ite_eq_right (by omega),coeff_zero]
  rw [line_coeff hp,entry_zoom_zero _ (by decide : 0 < 2) hv]

theorem EndPoint.lines (e : EndPoint z ε) :
    line 7 0 (MvPolynomial.C ε*center z (den K)) = X^7 ∧
      line 7 1 (MvPolynomial.C ε*center z (den K)) = 7*C ε*X^8 := by
  have ht := e.weight.C_mul ε
  rw [e.denominator,← vertical_C,← map_mul] at ht ⊢
  rw [line_monomial (d := 7) ht,line_monomial (d := 7) ht,coeff_C_mul,coeff_C_mul,
    show 0+7 = 7+0 from rfl,add_comm 1,coeff_X_pow_mul,coeff_X_pow_mul,coeff_zero_eq_eval_zero,
    eval_pow,eval_add,eval_C,eval_X,zero_add,e.seven,e.sq,map_one,one_mul]
  have hd : ((X+C ε)^7).coeff 1 = 7 := by
    have he := congrArg (fun A : Polynomial K => A.eval 0) (derivative_pow (X+C ε) 7)
    rw [← coeff_zero_eq_eval_zero,coeff_derivative] at he
    simpa [e.six] using he
  rw [hd,map_mul,map_ofNat]
  exact ⟨rfl,by ring⟩

theorem line_difference (hp : Bound (inward 1 2) P (-28))
    (hq : Bound (inward 1 2) Q (-28)) (hx : x K^8 ∣ P-Q) (i : ℕ) :
    (line 28 i P-line 28 i Q).natDegree ≤ 12+i := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub]
  by_cases hv : i+28 ≡ 1*j [MOD 2]
  · unfold Nat.ModEq at hv
    rcases lt_or_ge (i+28) j with hl|hl
    · rw [coeff_eq_zero_of_natDegree_lt ((line_le (d := 28) hp i).trans_lt hl),
        coeff_eq_zero_of_natDegree_lt ((line_le (d := 28) hq i).trans_lt hl),sub_zero]
    have he : i+28 = 2*((i+28-j)/2)+j := by omega
    rw [line_entry hp he,line_entry hq he,← entry_sub]
    exact x_dvd_entry hx (by omega) _
  rw [line_coeff (d := 28) hp,line_coeff (d := 28) hq,
    entry_zoom_zero _ (by decide : 0 < 2) hv,entry_zoom_zero _ (by decide : 0 < 2) hv,sub_zero]

theorem Site.high (h : Site P Q Z m J) (hs : Bound (inward 1 2) S (-7))
    (hl : line 7 0 S = X^7) (hn : line 7 1 S = 7*C ε*X^8)
    (hx : x K^8 ∣ S*Q-P*Z) :
    let A := line 14 0 P
    let a := line 14 1 P
    let B := line 21 0 Q
    let b := line 21 1 Q
    let F := line 14 0 Z
    let G := line 14 1 Z
    (A*F-X^7*B).natDegree ≤ 12 ∧
      (A*G+a*F-(X^7*b+7*C ε*X^8*B)).natDegree ≤ 13 := by
  have hd := line_difference (h.p.mul h.z) (hs.mul h.q) ((dvd_neg.mpr hx).trans
    (by rw [neg_sub]))
  have hp : expandAt 28 (P*Z) = expandAt 14 P*expandAt 14 Z := h.p.reindex_mul h.z _
  have hq : expandAt 28 (S*Q) = expandAt 7 S*expandAt 21 Q := hs.reindex_mul h.q _
  have h₀ := hd 0
  have h₁ := hd 1
  simp only [line,hp,hq,coeffX_zero,map_mul,first_product] at h₀ h₁ hl hn ⊢
  rw [hl] at h₀
  rw [hl,hn] at h₁
  exact ⟨h₀,h₁⟩

end J2.TwoTwentyEight

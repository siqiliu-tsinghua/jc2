module

public import J2.Twenty375.Decic
public import J2.Twenty375.Marked
public import J2.TripleSpectrum.Point
public import J2.Poles.Reverse

/-! # Nonvanishing of the marked coefficient on every regular line -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


open TripleSpectrum

private theorem point_dx (z : K) (P : Plane K) :
    point z (MvPolynomial.pderiv 0 P) = derivative (point z P) := by
  ext i
  rw [point_coeff,coeffX_dx,eval_mul,eval_add,eval_natCast,eval_one,coeff_derivative,point_coeff]
  ring

private theorem point_le (h : Bound (axis 0) P m) (z : K) : (point z P).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [point_coeff,h.coeffX_zero (by omega : (m:ℤ) < i),eval_zero]

private theorem axis_eq : axis 0 = dir 1 0 := by funext i; fin_cases i <;> rfl

private theorem reversed (h : Bound (axis 0) P m) (z : K) :
    point z (reindex (dir 1 0) m 1 P) = Polynomial.reflect m (point z P) := by
  have hd : Bound (axis 0) (reindex (dir 1 0) m 1 P) m := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := reindex_hit hd
    rw [wt_axis,idx_left,wt_dir]; omega
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ m
  · have he : revAt m i = m-i := by exact revAt_le hi
    rw [he,point_coeff,point_coeff]
    congr 1
    ext j
    rw [coeffX_coeff,coeffX_coeff]
    rw [axis_eq] at h
    exact h.reindex_entry (by omega)
  have he : revAt m i = i := by exact revAt_eq_self_of_lt (by omega)
  rw [he,point_coeff,point_coeff,hd.coeffX_zero (by omega : (m:ℤ) < i),
    h.coeffX_zero (by omega : (m:ℤ) < i)]

private theorem exact_degree (h : Bound (axis 0) P m)
    (hz : (border P).eval z ≠ 0) : (Polynomial.reflect m (point z P)).natDegree = m := by
  refine le_antisymm (natDegree_reflect_le.trans (max_le le_rfl (point_le h z)))
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_reflect,show revAt m m = 0 by rw [revAt_le le_rfl,tsub_self],point_coeff,coeffX_zero]
  exact hz

private theorem after_reverse (h : A.natDegree ≤ m) (hd : X^n ∣ A) :
    (Polynomial.reflect m A).natDegree ≤ m-n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_reflect]
  by_cases he : j ≤ m
  · rw [show revAt m j = m-j by exact revAt_le he]
    exact X_pow_dvd_iff.mp hd _ (by omega)
  rw [show revAt m j = j by exact revAt_eq_self_of_lt (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem reverse_correction (ha : A.natDegree ≤ 10) (hb : B.natDegree ≤ 15)
    (h : X^22 ∣ B^2-A^3+C a*X^20*A+C b*X^30) :
    ((Polynomial.reflect 15 B)^2-(Polynomial.reflect 10 A)^3+C a*Polynomial.reflect 10 A+C b).natDegree ≤ 8 := by
  have he := after_reverse (m := 30) (by compute_degree; omega) h
  have hr : Polynomial.reflect 30 (B^2) = (Polynomial.reflect 15 B)^2 := by
    rw [sq,sq]
    exact reflect_mul _ _ hb hb
  have hs : Polynomial.reflect 30 (A^3) = (Polynomial.reflect 10 A)^3 := by
    rw [pow_succ,pow_succ (Polynomial.reflect 10 A),reflect_mul (A^2) A (F := 20) (G := 10)
      (by rw [natDegree_pow]; omega) ha,sq,sq]
    exact congrArg (· * Polynomial.reflect 10 A) (reflect_mul A A ha ha)
  have ht : Polynomial.reflect 30 (C a*X^20*A) = C a*Polynomial.reflect 10 A := by
    rw [show 30 = 20+10 by rfl,reflect_mul _ _ (by compute_degree) ha,reflect_C_mul_X_pow,
      show revAt 20 20 = 0 by rw [revAt_le le_rfl,tsub_self],pow_zero,mul_one]
  rw [reflect_add,reflect_add,reflect_sub,hr,hs,ht,reflect_C_mul_X_pow,
    show revAt 30 30 = 0 by rw [revAt_le le_rfl,tsub_self],pow_zero,mul_one] at he
  exact he

private theorem reverse_division (ha : A.natDegree ≤ 10) (hb : B.natDegree ≤ 15)
    (ht : T.natDegree ≤ 5) (hu : u ≠ 0) (hd : X^7 ∣ C u*B-A*T) :
    (Polynomial.reflect 15 B-(C u⁻¹*Polynomial.reflect 5 T)*Polynomial.reflect 10 A).natDegree ≤ 8 := by
  have he := after_reverse (m := 15) (by compute_degree; omega) hd
  have ht' : Polynomial.reflect 15 (A*T) = Polynomial.reflect 10 A*Polynomial.reflect 5 T := reflect_mul _ _ ha ht
  rw [reflect_sub,reflect_C_mul,ht'] at he
  have hi : C u⁻¹*C u = 1 := by rw [← map_mul,inv_mul_cancel₀ hu,map_one]
  have hx := (natDegree_C_mul_le u⁻¹ _).trans he
  rw [mul_sub,← mul_assoc,hi,one_mul,mul_comm (Polynomial.reflect 10 A),← mul_assoc] at hx
  exact hx

theorem Lift.regular [CharZero K] (h : Lift P Q R f) (g : Next P Q f J)
    (hz : f.eval z ≠ 0) : (coeffX R 6).eval z ≠ 0 := by
  intro hw
  have hp : Bound (axis 0) P (↑(10:ℕ)) := g.leftDeg
  have hq : Bound (axis 0) Q (↑(15:ℕ)) := g.rightDeg
  have hd := reverse_source (L := 0) (i := 22) (j := 2)
    (P := P) (Q := Q) (E := 10) (F := 15) (by rw [← axis_eq]; exact hp)
    (by rw [← axis_eq]; exact hq) g.equation (by decide)
  have he : derivative (Polynomial.reflect 10 (point z P))*
      point z (MvPolynomial.pderiv 1 (reindex (dir 1 0) 15 1 Q))+
      derivative (Polynomial.reflect 15 (point z Q))*
      (-point z (MvPolynomial.pderiv 1 (reindex (dir 1 0) 10 1 P))) = C J*X^2 := by
    rw [← reversed hp,← reversed hq]
    have ht := congrArg (point z) hd
    rw [jac,map_sub,map_mul,map_mul,point_dx,point_dx,map_mul,point_C,map_pow,
      point_x,mul_comm _ (derivative _),sub_eq_add_neg,← mul_neg] at ht
    exact ht
  obtain ⟨u,v,hc⟩ := g.corrected
  have hv := map_dvd (point z) hc
  simp only [CommonRow.correction,map_pow,map_sub,map_mul,map_add,point_C,point_x] at hv
  have ht : (point z R).natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases (show i = 6 ∨ 6 < i by omega) with rfl|hh
    · rwa [point_coeff]
    exact coeff_eq_zero_of_natDegree_lt ((point_le (m := 6) h.bound z).trans_lt hh)
  have hn : (mark f).eval z ≠ 0 := by
    apply nodes_eval
    rw [mem_group (by decide : 0 < 9),rootMultiplicity_eq_zero hz]
    decide
  have hu := map_dvd (point z) h.division
  rw [map_pow,point_x,map_sub,map_mul,map_mul,map_pow,point_vertical,← map_pow] at hu
  apply decic (exact_degree hp (by rw [g.first,eval_pow]; exact pow_ne_zero _ hz))
    (exact_degree hq (by rw [g.second,eval_pow]; exact pow_ne_zero _ hz))
    (reverse_correction (point_le hp z) (point_le hq z) hv)
    (he.trans_ne (mul_ne_zero (C_ne_zero.mpr g.jn) (pow_ne_zero _ X_ne_zero)))
    (by rw [he]; compute_degree)
    (reverse_division (point_le hp z) (point_le hq z) ht (pow_ne_zero 3 hn) hu)

end J2.Twenty375

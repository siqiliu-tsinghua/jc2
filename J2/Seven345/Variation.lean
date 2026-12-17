module

public import J2.SevenPair.FirstOrder
public import J2.Seven345.Compare

/-! # The first variation for an arbitrary complementary factor -/

@[expose] public section
noncomputable section
namespace J2.Seven345
open Polynomial Residue Poles SevenPair TwoTwentyEight Check
open OneSixtyFive.Seven

variable {K : Type*} [Field K] {P Q A B : Plane K} {f M : K[X]}
    {a z ε v J c : K} {σ : ℕ → K} {n l : ℕ}

theorem local_seven (d : PairFactor f M 7 l) (e : EndPoint z ε) :
    ∃ N : K[X], f.comp (X+C z) = X^7*N ∧ N.eval 0 = ε*M.eval z ∧
      (derivative N).eval 0 = 7*M.eval z+ε*(derivative M).eval z := by
  refine ⟨(X+C ε)^7*M.comp (X+C z),?_,?_,?_⟩
  · rw [d.factor,mul_comp,pow_comp,e.shift,mul_pow,mul_assoc]
  · simp [eval_comp,e.seven]
  simp [derivative_mul,derivative_pow,derivative_comp,eval_comp,e.six,e.seven,map_ofNat]

variable [CharZero K]

theorem eighth (t : Site P Q A B a v J σ) :
    entry B 8 0 = (a/v^4)^2*Angle.eight (value σ 83) := by
  have hh : value σ 1019 = _ := t.rows.b.read 8 0 (by decide) (by decide)
  have ha := t.head
  have hv := t.nz
  rw [← Angle.eight_eq t.leading,hh]
  field_simp

variable (t : Site (center z P) (center z Q) A B (ε*M.eval z) v J σ)
    (d : PairFactor f M 7 l) (h : TwoEnds n P Q f J) (e : EndPoint z ε)
include t d h e

theorem shared [IsAlgClosed K] (hc : coeffX (Q^3-P^5) 3 = C c*f^14) :
    ε*M.eval z*(value σ 151*Angle.drift (value σ 83)) = 3*c*v^3 := by
  obtain ⟨N,hm,hl,_⟩ := local_seven d e
  rw [← odd_reduction t.leading]
  apply t.read (h.tie e) _ _ _ hl
  · rw [border_center,h.first,pow_comp,hm]
  · rw [border_center,h.second,pow_comp,hm]
  rw [← map_pow,← map_pow,← map_sub,coeffX_center,hc,mul_comp,C_comp,pow_comp,hm]

theorem next :
    value σ 233 = 3*logUnit M z ε := by
  obtain ⟨N,hm,hl,hj⟩ := local_seven d e
  have hn := t.head
  have he : entry (center z P) 0 22 = 3*(ε*M.eval z)^2*(7*M.eval z+ε*(derivative M).eval z) := by
    rw [entry,← border_coeff,border_center,h.first,pow_comp,hm,mul_pow,← pow_mul,
      coeff_X_pow_mul _ (7*3) 1]
    have hx : (N^3).coeff 1 = (derivative (N^3)).eval 0 := by
      rw [← coeff_zero_eq_eval_zero,coeff_derivative]
      simp
    rw [hx,derivative_pow]
    norm_num [map_ofNat,hl,hj]
  change value σ (tag 0 42 0 22) = _
  rw [t.rows.p.read 0 22 (by decide) (by decide),he,logUnit]
  field_simp

theorem second :
    2*entry A 4 4 = ε*M.eval z/v^4*(2*value σ 151^2*Angle.variation (value σ 83)-
      logUnit M z ε*Angle.amp (value σ 83)) := by
  have ht := Angle.variation_eq t.leading
  have hh : value σ 877 = _ := t.rows.a.read 4 4 (by decide) (by decide)
  rw [next t d h e,hh] at ht
  have ha := t.head
  have hv := t.nz
  generalize ε*M.eval z = a₀ at ht ha ⊢
  field_simp at ht ⊢
  linear_combination ht/3

end J2.Seven345

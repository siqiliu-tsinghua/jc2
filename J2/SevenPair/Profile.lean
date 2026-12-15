module

public import J2.SevenPair.Common
public import J2.SevenPair.Clock

/-! # The leading unit, its derivative and the two nondegenerate frames -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}
variable {σ τ : ℕ → K}
open OneSixtyFive.Seven Check

def leadUnit (a z ε : K) := ε*(z+a)

def jet (a z ε : K) := 7*(z+a)+ε

theorem Linear.nonzero (d : Linear f a) (e : EndPoint z ε) : leadUnit a z ε ≠ 0 := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [leadUnit] using d.left
  simpa [leadUnit] using d.right

theorem Linear.jet_ne [CharZero K] [IsAlgClosed K] (d : Linear f a)
    (h : Pair P Q f J) (e : EndPoint z ε) : jet a z ε ≠ 0 := by
  have ha : a ≠ 0 := by simpa using d.left
  have ho := d.octic_zero h
  intro hz
  unfold jet at hz
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have he : a = 1/7 := by linear_combination hz/7
    norm_num [he,octic] at ho
  have he : a = -8/7 := by linear_combination hz/7
  norm_num [he,octic] at ho

theorem Linear.local_factor (d : Linear f a) (e : EndPoint z ε) :
    ∃ M : Polynomial K, f.comp (X+C z) = X^7*M ∧ M.eval 0 = leadUnit a z ε ∧
      (derivative M).eval 0 = jet a z ε := by
  refine ⟨(X+C ε)^7*(X+C z+C a),?_,?_,?_⟩
  · rw [d.factor,mul_comp,pow_comp,e.shift,mul_pow,mul_assoc,add_comp,X_comp,C_comp]
  · simp [leadUnit,e.seven]
  simp [jet,derivative_mul,derivative_pow,e.six,e.seven,map_ofNat]

theorem Linear.next (d : Linear f a) (h : Pair P Q f J) (e : EndPoint z ε) :
    entry (center z P) 0 22 = 3*leadUnit a z ε^2*jet a z ε := by
  obtain ⟨M,hm,hl,hj⟩ := d.local_factor e
  rw [entry,← border_coeff,border_center,h.first,pow_comp,hm,mul_pow,← pow_mul,
    coeff_X_pow_mul _ (7*3) 1]
  have hx : (M^3).coeff 1 = (derivative (M^3)).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [hx,derivative_pow]
  norm_num [map_ofNat,hl,hj]

theorem Linear.common {c : K} (d : Linear f a) (h : Pair P Q f J) (e : EndPoint z ε)
    (hc : coeffX (Q^3-P^5) 3 = C c*f^14) :
    ∃ M : Polynomial K, border (center z P) = (X^7*M)^3 ∧ border (center z Q) = (X^7*M)^5 ∧
      coeffX (center z Q^3-center z P^5) 3 = C c*(X^7*M)^14 ∧ M.eval 0 = leadUnit a z ε := by
  obtain ⟨M,hm,hl,_⟩ := d.local_factor e
  refine ⟨M,?_,?_,?_,hl⟩
  · rw [border_center,h.first,pow_comp,hm]
  · rw [border_center,h.second,pow_comp,hm]
  rw [← map_pow,← map_pow,← map_sub,coeffX_center,hc,mul_comp,C_comp,pow_comp,hm]

theorem Site.next (t : Site (center z P) (center z Q) A B (leadUnit a z ε) v J σ)
    (d : Linear f a) (h : Pair P Q f J) (e : EndPoint z ε) :
    value σ 233 = 3*jet a z ε/leadUnit a z ε := by
  have hn := t.head
  change value σ (tag 0 42 0 22) = _
  rw [t.rows.p.read 0 22 (by decide) (by decide),d.next h e]
  field_simp

theorem Site.frame [CharZero K] [IsAlgClosed K]
    (t : Site (center z P) (center z Q) A B (leadUnit a z ε) v J σ)
    (d : Linear f a) (h : Pair P Q f J) (e : EndPoint z ε) : Frame σ := by
  refine ⟨t.leading,?_⟩
  change value σ 233 ≠ 0
  rw [t.next d h e]
  exact div_ne_zero (mul_ne_zero (by norm_num) (d.jet_ne h e)) t.head

end J2.SevenPair

module

public import J2.SevenPair.Profile
public import J2.SevenPair.Variation

/-! # Reading the common constant from the two odd variations -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}
variable {σ τ : ℕ → K}
open OneSixtyFive.Seven Check

variable [CharZero K] {c : K}

omit [CharZero K] in
theorem Site.read (t : Site P Q A B a v J σ) (ht : Tie P Q 3 5 7 2 5)
    (hp : border P = (X^7*M)^3) (hq : border Q = (X^7*M)^5)
    (hc : coeffX (Q^3-P^5) 3 = C c*(X^7*M)^14) (hm : M.eval 0 = a) :
    a*(9*value σ 443+18*value σ 433*value σ 347-
      15*value σ 163-60*value σ 151*value σ 73) = 3*c*v^3 := by
  have ha := t.head
  have he := read_common ht hp hq hc hm
  have h₁ : value σ 443 = _ := t.rows.q.read 3 28 (by decide) (by decide)
  have h₂ : value σ 433 = _ := t.rows.q.read 1 33 (by decide) (by decide)
  have h₃ : value σ 347 = _ := t.rows.q.read 2 30 (by decide) (by decide)
  have h₄ : value σ 163 = _ := t.rows.p.read 3 14 (by decide) (by decide)
  have h₅ : value σ 151 = _ := t.rows.p.read 1 19 (by decide) (by decide)
  have h₆ : value σ 73 = _ := t.rows.p.read 2 16 (by decide) (by decide)
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 5 ha)
  linear_combination 3*v^3*he

theorem odd_reduction (r : Frame σ) :
    9*value σ 443+18*value σ 433*value σ 347-
      15*value σ 163-60*value σ 151*value σ 73 = value σ 151*Angle.drift (value σ 83) := by
  have he : value σ 73 = 1 := r.unit
  have hl := r.solve433
  have hr := r.leading (347,3,[(1,5)]) (by decide +kernel)
  norm_num [eval_form,Check.eval,value_one] at hl hr
  rw [he,← Angle.drift_eq r,Angle.odd]
  linear_combination -10*hl-6*value σ 433*hr

theorem Site.shared [IsAlgClosed K]
    (t : Site (center z P) (center z Q) A B (leadUnit a z ε) v J σ)
    (d : Linear f a) (h : Pair P Q f J) (e : EndPoint z ε)
    (hc : coeffX (Q^3-P^5) 3 = C c*f^14) :
    leadUnit a z ε*(value σ 151*Angle.drift (value σ 83)) = 3*c*v^3 := by
  obtain ⟨M,hp,hq,hd,hm⟩ := d.common h e hc
  rw [← odd_reduction (t.frame d h e)]
  exact t.read (h.tie e) hp hq hd hm

theorem Site.source_eq (t : Site P Q A B a v J σ) :
    Angle.source (value σ 83) = -(a⁻¹)^8*v^22*J := by
  rw [← Angle.source_eq t.leading,value_mul]
  exact t.law

theorem Site.six_eq (t : Site P Q A B a v J σ) :
    entry B 6 5 = a^2/v^6*Angle.six (value σ 83) := by
  have hh : value σ 1009 = _ := t.rows.b.read 6 5 (by decide) (by decide)
  have ha := t.head
  have hv := t.nz
  rw [← Angle.six_eq t.leading,hh]
  field_simp

theorem Site.amp_eq (t : Site P Q A B a v J σ) :
    entry A 4 3 = a/v^4*Angle.amp (value σ 83) := by
  have hh : value σ 653 = _ := t.rows.a.read 4 3 (by decide) (by decide)
  have ha := t.head
  have hv := t.nz
  rw [← Angle.amp_eq t.leading,hh]
  field_simp

theorem Site.second [IsAlgClosed K]
    (t : Site (center z P) (center z Q) A B (leadUnit a z ε) v J σ)
    (d : Linear f a) (h : Pair P Q f J) (e : EndPoint z ε) :
    2*entry A 4 4 = leadUnit a z ε/v^4*(2*value σ 151^2*Angle.variation (value σ 83)-
      (jet a z ε/leadUnit a z ε)*Angle.amp (value σ 83)) := by
  have ht := Angle.variation_eq (t.frame d h e)
  have hh : value σ 877 = _ := t.rows.a.read 4 4 (by decide) (by decide)
  rw [t.next d h e,hh] at ht
  have ha := t.head
  have hv := t.nz
  field_simp at ht ⊢
  linear_combination ht/3

end J2.SevenPair

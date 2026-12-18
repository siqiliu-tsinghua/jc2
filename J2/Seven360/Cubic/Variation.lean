module

public import J2.Seven360.Cubic.Site
public import J2.SevenPair.FirstOrder

/-! # Two angular equations from a common odd variation -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


open SevenPair TwoTwentyEight Moment

variable {D₀ E₀ A₀ B₀ : Plane K}

open OneSixtyFive.Seven Check

variable {σ : ℕ → K} {v c : K}

omit [CharZero K] [IsAlgClosed K] in
theorem Twins.defect (h : Twins P Q f J n) : x K^22 ∣ localJac 9 45 P (Q^3-P^5) := by
  rw [localJac_sub,show localJac 9 45 P (Q^3) =
      ↑(3:ℕ)*Q^(3-1)*localJac 9 15 P Q from localJac_pow 9 15 P Q 3,
    show localJac 9 45 P (P^5) =
      ↑(5:ℕ)*P^(5-1)*localJac 9 9 P P from localJac_pow 9 9 P P 5,
    show localJac 9 9 P P = 0 by unfold localJac; ring,mul_zero,sub_zero,
    show localJac 9 15 P Q = MvPolynomial.C J*x K^22 from h.equation]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

omit [IsAlgClosed K] in
/-- The same constant controls the first odd variation at every centre. -/
theorem Twins.common (h : Twins P Q f J n) :
    ∃ c : K, coeffX (Q^3-P^5) 3 = C c*f^14 := by
  have h₁ : x K^1 ∣ Q^3-P^5 := by
    rw [pow_one]
    apply x_dvd
    rw [map_sub,map_pow,map_pow,h.first,h.second,← pow_mul,← pow_mul,sub_eq_zero]
  have h₃ : x K^3 ∣ Q^3-P^5 := by
    apply dvd_raise h₁ (by decide)
    intro i hi hu hd hn
    have hr := localJac_relation hd h.defect (by omega)
    rw [h.first] at hr
    have ht := hr.orders (by decide) (pow_ne_zero _ h.monic.ne_zero) hn
      (by rw [natDegree_pow,h.degree]; have := h.pos; omega) 0
    rw [order_pow h.monic.ne_zero,h.leftRoot] at ht
    omega
  have ht := localJac_relation h₃ h.defect (by decide)
  rw [h.first] at ht
  by_cases hz : coeffX (Q^3-P^5) 3 = 0
  · exact ⟨0,by simp [hz]⟩
  have he : RowRel 9 (45-↑(3:ℕ)) (f^3) (f^14) := by
    rw [show (45:ℤ)-↑(3:ℕ) = ↑(14:ℕ)*3 by decide]
    apply RowRel.pow
    norm_num [RowRel,derivative_pow,map_ofNat]
    ring
  obtain ⟨c,_,hc⟩ := ht.unique he (by decide) (pow_ne_zero _ h.monic.ne_zero)
    hz (pow_ne_zero _ h.monic.ne_zero)
  exact ⟨c,hc⟩

omit [CharZero K] [IsAlgClosed K] in
theorem derivAt (d : Linear f a) (h : Twins P Q f J 15) (e : EndPoint z ε) :
    entry (center z P) 0 22 = 3*leadUnit a z ε^2*jet a z ε := by
  obtain ⟨M,hm,hl,hj⟩ := d.local_factor e
  rw [entry,← border_coeff,border_center,h.first,pow_comp,hm,mul_pow,← pow_mul,
    coeff_X_pow_mul _ (7*3) 1]
  have hx : (M^3).coeff 1 = (derivative (M^3)).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [hx,derivative_pow]
  norm_num [map_ofNat,hl,hj]

omit [CharZero K] [IsAlgClosed K] in
theorem commonAt {c : K} (d : Linear f a) (h : Twins P Q f J 15) (e : EndPoint z ε)
    (hc : coeffX (Q^3-P^5) 3 = C c*f^14) :
    ∃ M : Polynomial K, border (center z P) = (X^7*M)^3 ∧ border (center z Q) = (X^7*M)^5 ∧
      coeffX (center z Q^3-center z P^5) 3 = C c*(X^7*M)^14 ∧ M.eval 0 = leadUnit a z ε := by
  obtain ⟨M,hm,hl,_⟩ := d.local_factor e
  refine ⟨M,?_,?_,?_,hl⟩
  · rw [border_center,h.first,pow_comp,hm]
  · rw [border_center,h.second,pow_comp,hm]
  rw [← map_pow,← map_pow,← map_sub,coeffX_center,hc,mul_comp,C_comp,pow_comp,hm]

omit [CharZero K] [IsAlgClosed K] in
theorem nextAt (t : Site (center z P) (center z Q) A₀ B₀ (leadUnit a z ε) v J σ)
    (d : Linear f a) (h : Twins P Q f J 15) (e : EndPoint z ε) :
    value σ 233 = 3*jet a z ε/leadUnit a z ε := by
  have hn := t.head
  change value σ (tag 0 42 0 22) = _
  rw [t.rows.p.read 0 22 (by decide) (by decide),derivAt d h e]
  field_simp

theorem shared
    (t : Site (center z P) (center z Q) A₀ B₀ (leadUnit a z ε) v J σ)
    (d : Linear f a) (h : Twins P Q f J 15) (e : EndPoint z ε)
    (hc : coeffX (Q^3-P^5) 3 = C c*f^14) :
    leadUnit a z ε*(value σ 151*Angle.drift (value σ 83)) = 3*c*v^3 := by
  obtain ⟨M,hp,hq,hd,hm⟩ := commonAt d h e hc
  rw [← odd_reduction t.leading]
  exact t.read (h.tie e) hp hq hd hm

omit [IsAlgClosed K] in
theorem second
    (t : Site (center z P) (center z Q) A₀ B₀ (leadUnit a z ε) v J σ)
    (d : Linear f a) (h : Twins P Q f J 15) (e : EndPoint z ε) :
    2*entry A₀ 4 4 = leadUnit a z ε/v^4*(2*value σ 151^2*Angle.variation (value σ 83)-
      (jet a z ε/leadUnit a z ε)*Angle.amp (value σ 83)) := by
  have ht := Angle.variation_eq t.leading
  have hh : value σ 877 = _ := t.rows.a.read 4 4 (by decide) (by decide)
  rw [nextAt t d h e,hh] at ht
  have ha := t.head
  have hv := t.nz
  field_simp at ht ⊢
  linear_combination ht/3

end Cubic

end J2.Seven360

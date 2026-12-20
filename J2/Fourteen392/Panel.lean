module

public import J2.Fourteen392.CommonFourth
public import J2.Orbit360.AngleRoot

/-! # 四重根处的角展开和第四阶差 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction
variable {u : Finset K}

open Orbit360
variable {E : Plane K} {F D N S M : K[X]} {c d s r η p e : K}

structure Panel (E G U : Plane K) (J d : K) (F : K[X]) : Prop where
  left : ∀ n k, 12+n < 3*k → entry E n k = 0
  right : ∀ n k, 16+n < 3*k → entry G n k = 0
  jac : ∀ n k, bracket 12 16 3 (entry E) (entry G) n k =
    if n = 0 ∧ k = 9 then J else 0
  first : Ratio E G U 4 3
  firstColumn : ∀ n, entry E n 0 = (F^3).coeff n
  secondColumn : ∀ n, entry G n 0 = (F^4).coeff n
  diagonal : ∀ n ≤ 3, entry (G^3) n n = entry (E^4) n n
  fourth : entry (G^3) 4 4 - entry (E^4) 4 4 = d

omit [CharZero K] [IsAlgClosed K] in
theorem diagonal_fourth (hp : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) P (-(↑(12:ℕ):ℤ)))
    (hq : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) Q (-(↑(16:ℕ):ℤ)))
    (hd : coeffX (Q^3-P^4) 4 = C c*(X^4*F)^10) :
    entry (ang 1 3 16 Q ^ 3) 4 4 - entry (ang 1 3 12 P ^ 4) 4 4 = c*F.eval 0^10 := by
  have h₁ : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) (P^4) (-(↑(4*12:ℕ):ℤ)) := by
    rw [Nat.cast_mul,← mul_neg]; exact hp.pow _
  have h₂ : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) (Q^3) (-(↑(3*16:ℕ):ℤ)) := by
    rw [Nat.cast_mul,← mul_neg]; exact hq.pow _
  rw [← ang_power hp,← ang_power hq,ang_read h₁ (by decide) (j := 40) (by decide),
    ang_read h₂ (by decide) (j := 40) (by decide),← entry_sub,← coeffX_coeff,hd,
    coeff_C_mul,mul_pow,← pow_mul,coeff_X_pow_mul,coeff_zero_eq_eval_zero,eval_pow]

theorem Twelve.panel (h : Twelve P Q f J) (hz : f.rootMultiplicity 0 = 4)
    (hf : f = X^4*F) (hd : x K^4 ∣ Q^3-P^4) (hc : coeffX (Q^3-P^4) 4 = C c*f^10)
    {v : ℕ → K → K} (hv : Trace P Q f v) :
    ∃ U, Panel (ang 1 3 12 P) (ang 1 3 16 Q) U J (c*F.eval 0^10) F ∧
      ∀ i ≤ 4, entry U (4-i) 3 = v i 0 := by
  have hs := h.chart hz (by decide)
  simp only [center,map_zero,add_zero,subst_id] at hs
  have t := TwoHundred.central_tie hs
  obtain ⟨he,hl,hr,hj⟩ := center_bounds t hs.first (J := J) h.equation
  have ht (i : ℕ) (hi : i ≤ 4) :
      ∃ U, Ratio (ang 1 3 12 P) (ang 1 3 16 Q) U (4-i) 3 ∧ entry U (4-i) 3 = v i 0 := by
    have h₀ := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by rw [hz]; decide)
    have hx : Value (P^1) (test 0 0 ^ i*Q^1) (1*12) 160 3 (v i 0) := by
      simpa [hz,center,Orbit360.test] using hv.value _ hi 0 h₀
    simpa only [pow_one] using central_ratio (n := 16) (r := 4-i) hx (by decide)
      t.first t.second (by omega) (by omega) (by omega)
  obtain ⟨U,hU,h₀⟩ := ht 0 (by decide)
  refine ⟨U,⟨hl,hr,hj,hU,column (l := 12) t.first ?_ rfl,column (l := 16) t.second ?_ rfl,
    diagonal t.first t.second hd,diagonal_fourth t.first t.second (hf ▸ hc)⟩,?_⟩
  · rw [coeffX_zero,h.first,hf,mul_pow,← pow_mul]
  · rw [coeffX_zero,h.second,hf,mul_pow,← pow_mul]
  intro i hi
  obtain ⟨W,hW,hw⟩ := ht i hi
  exact (hU.unique hW he (by omega) le_rfl le_rfl le_rfl).trans hw

def swing (F D : K[X]) := 3*F*(X*F*derivative D-(10*F+3*X*derivative F)*D)

omit [CharZero K] [IsAlgClosed K] in
theorem swing_at (hp : coeffX P 1 = 3*f*(f*derivative N-3*derivative f*N))
    (hf : f.comp (X+C a) = X^4*F) (hn : N.comp (X+C a) = X^2*D) :
    coeffX (center a P) 1 = X^9*swing F D := by
  have hh : coeffX (center a P) 1 = 3*f.comp (X+C a)*
      (f.comp (X+C a)*derivative (N.comp (X+C a))-
        3*derivative (f.comp (X+C a))*N.comp (X+C a)) := by
    rw [coeffX_center,hp]
    norm_num [mul_comp,sub_comp,derivative_comp,derivative_X_add_C,ofNat_comp]
  rw [hh,hf,hn,swing]
  norm_num [derivative_mul,derivative_pow,map_ofNat]
  ring

end J2.Fourteen392

module

public import J2.ThreeEightyNine.FiveCubic

/-! # Common denominators for three rows of the fivefold orbit -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {H L F : K[X]} {l d e : ℕ} {M W : K[X]} {r : K} {D : K[X]}

namespace Five

omit [CharZero K] [IsAlgClosed K] in
theorem cancel_degree (hf : F ≠ 0) (h : (F*H).natDegree ≤ F.natDegree + d) :
    H.natDegree ≤ d := by
  by_cases hh : H = 0
  · simp [hh]
  rw [natDegree_mul hf hh] at h
  omega

theorem constant (g : Five P Q R T f J A) (h : Mother f F L W r) :
    transform F (row T 3) = C (entry (T 2) 3 65) := by
  change numerator _ F = _
  have hh := numerator_top _ h.cubic (show F.natDegree = 0+2+1 from h.three)
    (g.gap 0) (by rw [row_pow]; exact g.toThree.seed)
  obtain ⟨hd,he⟩ := hh
  rw [leadingCoeff,hd,row_pow] at he
  exact (eq_C_of_natDegree_eq_zero hd).trans (congrArg C he)

theorem common (g : Five P Q R T f J A) (h : Mother f F L W r)
    (k : ℕ) : transform (F^(k+1)) (row T 3) = F^k*C (entry (T 2) 3 65) := by
  rw [pow_succ,transform_extend (by
    intro H; simpa using g.toThree.full_denominator h (r:=0) (by decide) H),g.constant h]

theorem first_row (g : Five P Q R T f J A) (h : Mother f F L W r)
    (hd : H.natDegree ≤ 7) (k : ℕ) :
    transform (F^(k+4)) (twist (row T 4) H) = H*(F^k*numer T F 1) := by
  have he : ∀ G, row T 4 (F^4*G) = 0 := g.toThree.full_denominator h (r:=1) (by decide)
  rw [pow_add,transform_twist (by
    intro G; rw [mul_comm (F^k),mul_assoc]; exact he _) (numerator_zero (g.gap 1) hd),
    transform_extend he]
  rfl

theorem remainder (g : Five P Q R T f J A) (h : Mother f F L W r)
    (ht : Tests T A (F*M) z) (hd : M.natDegree = 2) :
    (M*numer T F 1-C (A*entry (T 2) 3 65)*F^2).natDegree ≤ 3 := by
  have hs := numerator_degree _ (F^4) (d:=6) (by rw [natDegree_pow,h.three])
    (simple_zero ht)
  change (transform (F^4) (twist (row T 4) (F*M) - A • row T 3)).natDegree ≤ 6 at hs
  have hh := g.first_row h (H:=F*M) (natDegree_mul_le.trans (by rw [h.three,hd]; decide)) 0
  rw [pow_zero,one_mul] at hh
  rw [map_sub,map_smul,hh,g.common h 3,smul_eq_C_mul] at hs
  apply cancel_degree h.cubic.ne_zero
  rw [h.three,map_mul,show F*(M*numer T F 1-C A*C (entry (T 2) 3 65)*F^2) =
      F*M*numer T F 1-C A*(F^3*C (entry (T 2) 3 65)) by ring]
  exact hs

theorem linear (g : Five P Q R T f J A) (h : Mother f F L W r)
    (hd : D.natDegree = 3)
    (hz : ∀ j < 7, (twist (row T 4) (F*D) - A • twist (row T 3) (X-C z)) (X^j) = 0) :
    (D*numer T F 1-C (A*entry (T 2) 3 65)*(X-C z)*F^2).natDegree ≤ 1 := by
  have hs := numerator_degree _ (F^4) (d:=4) (by rw [natDegree_pow,h.three]) hz
  change (transform (F^4) (twist (row T 4) (F*D) - A • twist (row T 3) (X-C z))).natDegree ≤ 4 at hs
  have hh := g.first_row h (H:=F*D) (natDegree_mul_le.trans (by rw [h.three,hd]; decide)) 0
  rw [pow_zero,one_mul] at hh
  have he : ∀ G, row T 3 (F^4*G) = 0 := by
    intro G
    rw [pow_succ',mul_assoc]
    simpa using g.toThree.full_denominator h (r:=0) (by decide) (F^3*G)
  rw [map_sub,map_smul,hh,transform_twist he (numerator_zero (g.gap 0)
    (by rw [natDegree_X_sub_C]; decide)),g.common h 3,smul_eq_C_mul] at hs
  apply cancel_degree h.cubic.ne_zero
  rw [h.three,map_mul,show F*(D*numer T F 1-C A*C (entry (T 2) 3 65)*(X-C z)*F^2) =
      F*D*numer T F 1-C A*((X-C z)*(F^3*C (entry (T 2) 3 65))) by ring]
  exact hs

end Five

end J2.ThreeEightyNine.Eights

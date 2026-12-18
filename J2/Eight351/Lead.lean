module

public import J2.Eight351.Together
public import J2.Octuple.Next

/-! # A nonzero leading minor of size one or two -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial Poles Residue
open scoped Classical

open Octuple Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K} {u a b c v : K} {T : ℕ → Plane K} {p q r i : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem lead (h : Face 2 3 3 2 30 P Q f J) (hs : Trio f z w u)
    (t : ∀ j, Residue.Table P (y K^j*Q) (T j) (2*30) (j+3*30) 4) :
    ∃ q : ℕ, (q = 1 ∨ q = 2) ∧ (principal (forward T (2*30)) q).det.coeff (q*3) ≠ 0 := by
  obtain ⟨a,b,c,sa,sb,sc,hv⟩ := voices h hs
  have ht (j : ℕ) : At 3 (forward T (2*30) j) (z^j*a+w^j*b+u^j*c) := by
    have he {k : ℕ} := marked (k := k) h hs sa sb sc ((t j).forward 30)
    have hd : X^3 ∣ forward T (2*30) j := by
      apply X_pow_dvd_iff.mpr
      intro k hk
      rw [forward,slice_coeff,he hk.le,ite_eq_right hk.ne]
    obtain ⟨g,hg⟩ := hd
    refine ⟨g,hg,?_⟩
    have hx : (forward T (2*30) j).coeff 3 = z^j*a+w^j*b+u^j*c := by
      rw [forward,slice_coeff,he le_rfl,ite_eq_left rfl]
    rwa [hg,← zero_add 3,coeff_X_pow_mul,coeff_zero_eq_eval_zero] at hx
  have he (q : ℕ) := At.det (r := fun _ : Fin q => 3) (s := fun _ => 0)
    (A := principal (forward T (2*30)) q)
    (G := Matrix.of fun r s : Fin q => z^(r.val+s.val)*a+w^(r.val+s.val)*b+u^(r.val+s.val)*c)
    fun r s => ht (r.val+s.val)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero]
    at he
  by_cases hn : a+b+c = 0
  · refine ⟨2,.inr rfl,?_⟩
    rw [(he 2).coeff,Matrix.det_fin_two]
    norm_num [hn]
    exact hv.resolve_left (by simp [hn])
  refine ⟨1,.inl rfl,?_⟩
  rw [(he 1).coeff,Matrix.det_fin_one]
  simpa using hn

end J2.Eight351

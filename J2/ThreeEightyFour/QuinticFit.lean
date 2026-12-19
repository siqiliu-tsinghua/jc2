module

public import J2.ThreeEightyFour.QuinticRecurrence
public import J2.Check.BoxBatch

/-! # Verifying computed coefficients through the cubic recurrence -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Good Check.Box

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

variable [CharP K 43]

theorem Profile.nontrivial (h : Profile f G t u) : f ≠ 1 := by
  rintro rfl
  have hc {m n : ℕ} {p : K[X]} (he : GD.Agree n (p^5) ((1:K[X])^m))
      (hp : p.coeff 0 = 1) (hd : p.natDegree < n) (hn : n ≤ 43) : p = 1 := by
    have ht := GD.theta_dvd (m := m) (n := 1) (f := 1) he
    rw [GD.theta_power _ _ _ (by decide),GD.xpow_cancel
      (by rw [eval_pow,← coeff_zero_eq_eval_zero,hp,one_pow]; exact one_ne_zero)] at ht
    exact (show Good.Segment m 5 n 1 p from ⟨coeff_one_zero,hp,ht⟩).constant
      (by decide) (by decide) hd hn
  have hg := hc h.pair h.g0 (h.dg.trans_lt (by decide)) (by decide)
  have ht := hc (m := 1) (by rw [pow_one]; exact h.first) h.t0 (h.dt.trans_lt
    (by decide : 3 < 6)) (by decide)
  have hu := hc h.second h.u0 (h.du.trans_lt (by decide)) (by decide)
  simpa [hg,ht,hu] using h.live

namespace Fit

def step (m i : ℕ) (F G : ℕ → Form) :=
  5 * Form.int i * G i - Form.total (fun j =>
    ((Form.int m+5)*Form.int (j+1) - 5*Form.int i)*F (j+1)*G (i-(j+1))) i

omit [CharP K 43] in
theorem read_step (e : Env K) (m i : ℕ) (F G : ℕ → Form) :
    Form.eval e (step m i F G) =
      rule m i (fun j => Form.eval e (F j)) (fun j => Form.eval e (G j)) := by
  simp [step,rule,Form.eval_ofNat e]

theorem matches_at {m k l : ℕ} {sz : Size} {F H : ℕ → Form} {e : Env K}
    (hf : f.coeff 0 = 1) (hg : G.coeff 0 = 1) (hs : ∀ j, ¬ 3 ∣ j → f.coeff j = 0)
    (h : GD.Agree n (G^5) (f^m)) (hn : 3*k < n) (hk : k < 43)
    (hF : ∀ i, Form.eval e (F i) = third f i) (hH : Form.eval e (H 0) = 1)
    (ht : ∀ i : Fin k, Form.test sz 43 l (step m (i.val+1) F H) = true) :
    ∀ i ≤ k, Form.eval e (H i) = third G i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simpa [third,hg] using hH
    | succ i =>
      have he := Form.verified e (by decide) (by decide) (ht ⟨i,hi⟩)
      dsimp only at he
      have hx := third_rule hf hg hs h (i := i+1) (by omega)
      rw [read_step,rule,sub_eq_zero] at he
      rw [rule,sub_eq_zero] at hx
      apply mul_left_cancel₀ (show 5*((↑(i+1 : ℕ)):K) ≠ 0 from
        mul_ne_zero (by exact_mod_cast (Good.natCast_nonzero (K := K) (p := 43)
          (by decide : 0 < 5) (by decide))) (Good.natCast_nonzero (p := 43) (by omega) (by omega)))
      rw [he,hx]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hF,ih _ (by omega) (by omega)]
end Fit

end J2.ThreeEightyFour.Quintic

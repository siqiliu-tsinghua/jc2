module

public import J2.Minors.RankOne
public import J2.MomentOrder.Ceiling
public import J2.Poles.Face

/-! # Progression of the first ten moments at the fourteenfold pole -/

@[expose] public section
noncomputable section
namespace J2.Fourteen345
open Polynomial Residue MomentOrder Minors Poles

variable {K : Type*} [Field K] {P Q R : Plane K} {F : K[X]} {J : K}
    {T : ℕ → Plane K} {M : ℕ → K[X]} {n : ℕ}

structure Signals (M : ℕ → K[X]) : Prop where
  first : (M 0).coeff 3 ≠ 0
  early : ∀ i j, j ≤ 9 → 5*i < 15+j → (M j).coeff i = 0
  fifth : (M 5).coeff 4 = 0
  last : (M 9).coeff 5 ≠ 0

private theorem indices (n : ℕ) :
    (∑ r : Fin (n+1), r.val)+(∑ s : Fin (n+1), s.val) = (n+1)*n := by
  conv_lhs => rhs; rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => i.val)]
  rw [← Finset.sum_add_distrib]
  have hh (r : Fin (n+1)) : r.val+(Fin.revPerm r).val = n := by
    change r.val+(Fin.rev r).val = n
    rw [Fin.val_rev]
    omega
  simp_rw [hh]
  simp

theorem bound [CharZero K] [IsAlgClosed K] (h : Data 4 5 3 2 18 4 P Q R F J)
    (hT : ∀ j, Residue.Table P (y K^j*Q) (T j) 72 (j+90) 4) (n : ℕ) :
    (principalDet (forward T 72) (n+1)).natDegree ≤ 3*(n+1)+(n+1)*(n+1)/6 := by
  have ht : Residue.Table P Q R 72 90 4 := h.table
  have hs : Source (invert 4 72 P) (invert 4 90 Q) 276 345 2 :=
    ht.source h.source (by decide) (by decide) (by decide)
  apply principal_degree ht hT (by decide) (k := 76) rfl (ratio_of_source hs) (by decide)
    (N := (n+1)*76+(n+1)*n*4) (by rw [indices])
  have hh := Nat.mod_lt ((n+1)*(n+1)) (by decide : 0 < 6)
  have he := Nat.mod_add_div ((n+1)*(n+1)) 6
  zify at he hh
  push_cast
  linarith only [he,hh]

private def cost (j : ℕ) := if j < 5 then 4 else 5

private theorem price (n : ℕ) (hn : n < 8) :
    3*(n+2)+(n+2)*(n+2)/6 < 3+(n+1)*cost (n+2) := by
  interval_cases n <;> decide

theorem Signals.impossible (s : Signals M)
    (hd : ∀ n, (principalDet M (n+1)).natDegree ≤ 3*(n+1)+(n+1)*(n+1)/6) : False := by
  have h₀ : X^3 ∣ M 0 := X_pow_dvd_iff.mpr fun i hi => s.early i 0 (by decide) (by omega)
  have h₁ : X^4 ∣ M 1 := X_pow_dvd_iff.mpr fun i hi => s.early i 1 (by decide) (by omega)
  have ha : M 0 ≠ 0 := fun he => s.first (by rw [he,coeff_zero])
  have hc : (M 0).natDegree ≤ 3 := by
    have he : principalDet M 1 = M 0 := by simp [principalDet,block]
    have hh := hd 0
    rw [he] at hh
    exact hh
  obtain ⟨t,ht,hb⟩ := first_ratio (k := 1) hc h₀ ha h₁
  have hp := progression h₀ ht
  have h (j : ℕ) (hj : j ≤ 9) : M j = M 0*t^j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      match j with
      | 0 => simp
      | 1 => simpa using hb
      | n+2 =>
        have hs : X^(cost (n+2)) ∣ M (n+2) := by
          apply X_pow_dvd_iff.mpr
          intro i hi
          unfold cost at hi
          split at hi
          · exact s.early i _ hj (by omega)
          by_cases he : n+2 = 5 ∧ i = 4
          · rw [he.1,he.2]
            exact s.fifth
          exact s.early i _ hj (by omega)
        apply principal_step (n := n+1) ha (fun l hl => ih l hl (by omega))
          ((hd (n+1)).trans_lt (price n (by omega))) h₀
        refine dvd_sub hs ((pow_dvd_pow X ?_).trans (hp (n+2)))
        unfold cost
        split <;> omega
  apply s.last
  rw [h 9 (by decide)]
  exact X_pow_dvd_iff.mp (hp 9) _ (by decide)

end J2.Fourteen345

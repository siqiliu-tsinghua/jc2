module

public import J2.Minors.RankOne
import J2.Residue.Division

/-! # Detecting a geometric progression from principal minors at finite precision -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue

variable {K : Type*} [Field K] {M : ℕ → K[X]} {t p q : K[X]} {n i h m k d l N : ℕ}

/-- Vanishing of all permitted initial coefficients forces vanishing up to N. -/
def Cut (M : ℕ → K[X]) (h m N : ℕ) : Prop :=
  X^m ∣ principalDet M h → X^N ∣ principalDet M h

theorem Cut.lower (hu : Cut M h m N) (he : l ≤ N) : Cut M h m l :=
  fun hd => (pow_dvd_pow _ he).trans (hu hd)

theorem Cut.of_degree (hd : (principalDet M h).natDegree < m) : Cut M h m N := by
  intro hh
  rw [eq_zero_of_dvd_of_natDegree_lt hh (by rwa [natDegree_X_pow])]
  exact dvd_zero _

theorem ratio_jet (h₀ : X^i ∣ p) (hne : p.coeff i ≠ 0) (h₁ : X^(i+k) ∣ q) (N : ℕ) :
    ∃ t : K[X], X^k ∣ t ∧ X^N ∣ q-p*t := by
  obtain ⟨f,rfl⟩ := h₀
  obtain ⟨g,rfl⟩ := h₁
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero] at hne
  obtain ⟨u,v,hu⟩ := invert_unit hne N
  refine ⟨X^k*(u*g),dvd_mul_right _ _,X^(i+k)*g*v,?_⟩
  linear_combination X^(i+k)*g*hu

theorem remove_power (hd : X^N ∣ p*q^n) (hp : p.coeff i ≠ 0)
    (hn : 0 < n) (hl : i+n*l ≤ N) : X^l ∣ q := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  by_contra he
  have hnq : q ≠ 0 := by intro e; simp [e] at he
  have hnp : p ≠ 0 := by intro e; simp [e] at hp
  have ht : (p*q^n).natTrailingDegree < N := by
    rw [natTrailingDegree_mul hnp (pow_ne_zero _ hnq),trailing_pow q hnq]
    exact lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (natTrailingDegree_le_of_ne_zero hp)
      (Nat.mul_lt_mul_of_pos_left ((natTrailingDegree_le_of_ne_zero he).trans_lt hj) hn)) hl
  exact (coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero hnp (pow_ne_zero _ hnq)))
    (X_pow_dvd_iff.mp hd _ ht)

theorem principal_jet (hn : 0 < n)
    (hprev : ∀ j < n+1, X^N ∣ M j - M 0*t^j)
    (hd : Cut M (n+1) (i+n*k) N) (hk : i+n*k ≤ N)
    (h₀ : X^i ∣ M 0) (ha : (M 0).coeff i ≠ 0)
    (hw : X^k ∣ M (n+1)-M 0*t^(n+1)) (hl : i+n*l ≤ N) :
    X^l ∣ M (n+1)-M 0*t^(n+1) := by
  let L (j : ℕ) := if j < n+1 then M 0*t^j else M j
  have hL : L 0 = M 0 := by simp [L]
  have hh : X^N ∣ principalDet M (n+1)-principalDet L (n+1) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeff_sub,sub_eq_zero]
    refine coeff_congr ?_ hj
    intro r s
    change X^N ∣ M (r.val+s.val) - L (r.val+s.val)
    unfold L
    split
    · exact hprev _ (by assumption)
    simp
  have he := principal_identity (M := L) (n := n) (t := t) (by
    intro j hj
    rw [hL]
    exact ite_eq_left hj)
  rw [hL,show L (n+1) = M (n+1) from ite_eq_right (lt_irrefl _)] at he
  have hb : X^(i+n*k) ∣ principalDet L (n+1) := by
    have hh' : X^(i+n*k) ∣ M 0*(M (n+1)-M 0*t^(n+1))^n := by
      rw [pow_add,mul_comm n k,pow_mul]
      exact mul_dvd_mul h₀ (pow_dvd_pow_of_dvd hw _)
    rw [← he] at hh'
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with u|u <;>
      simpa [u] using hh'
  have hm := hd (by simpa using dvd_add ((pow_dvd_pow _ hk).trans hh) hb)
  apply remove_power (p := M 0) _ ha hn hl
  rw [← he]
  exact dvd_mul_of_dvd_right (by simpa using dvd_sub hm hh) _

end J2.Minors

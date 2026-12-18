module

public import J2.Twenty345.Twins.Clock

/-! # The first-order correction in a seven-point fibre vanishes -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι R : Type*} [CommRing R] [Nontrivial R] {s : Finset ι}
    {x : ι → R} {c : R} {V : Polynomial R}

theorem sum_gap_unit {v : ι → R}
    (h : ∀ i ∈ s, v i*gap s x i = c*V.eval (x i)) (hi : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i-x j))
    (hv : V.natDegree < s.card) : ∑ i ∈ s, v i = c*V.coeff (s.card-1) := by
  let g (i : ι) := C (v i) * sites (s.erase i) x
  have he : ∑ i ∈ s, g i = C c * V := by
    apply sub_eq_zero.mp
    by_contra hn
    have hd : sites s x ∣ ∑ i ∈ s, g i - C c*V := by
      apply sites_dvd hi
      intro i hs
      simp only [eval_sub,eval_finsetSum,eval_mul,eval_C]
      rw [Finset.sum_eq_single_of_mem i hs]
      · simp [g,sites_gap,h i hs]
      intro j _ hne
      simp [g,sites_eval x (Finset.mem_erase.mpr ⟨hne.symm,hs⟩)]
    have hl := (sites_monic s x).natDegree_le_of_dvd hn hd
    rw [sites_degree] at hl
    apply hl.not_gt
    apply (natDegree_sub_le _ _).trans_lt
    refine max_lt ((natDegree_sum_le_of_forall_le _ _ (n := s.card-1) ?_).trans_lt (by omega))
      ((natDegree_C_mul_le _ _).trans_lt hv)
    intro i hs
    apply (natDegree_C_mul_le _ _).trans
    rw [sites_degree,Finset.card_erase_of_mem hs]
  rw [← coeff_C_mul,← he,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hs
  have hh := (sites_monic (s.erase i) x).coeff_natDegree
  rw [sites_degree,Finset.card_erase_of_mem hs] at hh
  unfold g
  rw [coeff_C_mul,hh,mul_one]

theorem fifth_moment [CharP R 5] {w : ι → ℤ} {α : R} (hc : s.card = 7)
    (hi : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i-x j)) (hu : IsUnit c)
    (h : ∀ i ∈ s, (w i:R)*gap s x i = c*(1-α*x i)) : α = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hh (k : ℕ) (hk : k ≤ 5) :
      (∑ i ∈ s, (w i:R)*x i^k) = c*(X^k-C α*X^(k+1)).coeff 6 := by
    have hd : (X^k-C α*X^(k+1)).natDegree < s.card := by
      rw [hc]
      apply (natDegree_sub_le ..).trans_lt
      apply max_lt
      · rw [natDegree_X_pow];omega
      exact (natDegree_C_mul_X_pow_le α _).trans_lt (by omega)
    have he := sum_gap_unit (v := fun i => (w i:R)*x i^k) (c := c) (fun i hi => ?_) hi hd
    · rwa [hc] at he
    rw [mul_right_comm,h i hi,eval_sub,eval_pow,eval_mul,eval_C,eval_pow,eval_X]
    ring
  have h₁ := congrArg (frobenius R 5) (hh 1 (by decide))
  norm_num [coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_X,map_sum,map_mul,frobenius_def] at h₁
  have h₅ := hh 5 le_rfl
  rw [h₁] at h₅
  norm_num [coeff_sub,coeff_X_pow,coeff_C_mul_X_pow] at h₅
  exact hu.mul_left_cancel (by rw [mul_zero];simpa using h₅)

open Twins

variable {K : Type*} [Field K] {t : Finset ι} {m : ι → ℕ} {A : ValuationSubring K}
    [CharP (ResidueField A) 5] {w y : ι → A} {a d u v : A} {z : ResidueField A}

theorem Patch.seven_log (h : Patch s w m u) (ht : t = fibre s (red w) z) (hc : t.card = 7)
    (f : Zoom t w y a d) (he : u = d^(t.card-1)*v) (p : Patch t y m v)
    (hv : IsUnit v) (hd : d^2 ∣ 5) :
    (derivative (sites (s \ t) (red w))).eval z = 0 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  have ha : residue A a = z := (f.center hi).symm.trans
    (mem_fibre.mp (ht ▸ hi : i ∈ fibre s (red w) z)).2
  let G := sites (s \ t) (red w)
  have hg : G.eval z ≠ 0 := by
    have hu := unit_outside ht ha
    rw [← residue_ne_zero_iff_isUnit,← eval_map_apply,sites_map,ha] at hu
    exact hu
  obtain ⟨α,hα⟩ := residue_surjective ((derivative G).eval z/G.eval z)
  have hl : Log (sites (s \ t) w) a α := by
    rw [Log,sites_map,ha,hα]
    exact (div_mul_cancel₀ _ hg).symm
  have h₀ : residue A α = 0 := by
    apply detect f.ne f.small hd
    intro S _ _ _ φ g
    obtain ⟨b,hb,hw⟩ := clock_first h f ⟨v,hv,he⟩ ht ha hl g
    refine fifth_moment hc ?_ hb hw
    intro j hj k hk hjk
    rw [Function.comp_apply,Function.comp_apply,← map_sub]
    apply IsUnit.map
    rw [← residue_ne_zero_iff_isUnit,map_sub,sub_ne_zero]
    exact fun e => hjk ((p.unit_clock hv).1 hj hk e)
  rw [hα,div_eq_zero_iff] at h₀
  exact h₀.resolve_right hg

end J2.Twenty345

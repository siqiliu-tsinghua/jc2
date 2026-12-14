module

public import J2.ClockReduction.Sites

/-! # Polynomials constant to the full order of every reduction fibre -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial

open scoped Classical

variable {ι α : Type*} {s : Finset ι} {x : ι → α} {z : α}

def fibre (s : Finset ι) (x : ι → α) (z : α) : Finset ι := s.filter (fun i => x i = z)

def Spread (s : Finset ι) (x : ι → α) := ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j

theorem mem_fibre {i : ι} : i ∈ fibre s x z ↔ i ∈ s ∧ x i = z := Finset.mem_filter

theorem fibre_sub (s : Finset ι) (x : ι → α) (z : α) : fibre s x z ⊆ s :=
  Finset.filter_subset _ _

theorem Spread.pair (h : Spread s x) : 1 < s.card :=
  let ⟨i,hi,j,hj,hn⟩ := h
  Finset.one_lt_card.mpr ⟨i,hi,j,hj,ne_of_apply_ne x hn⟩

theorem Spread.small (h : Spread s x) (z : α) : (fibre s x z).card < s.card := by
  obtain ⟨i,hi,j,hj,hn⟩ := h
  refine Finset.card_lt_card ⟨fibre_sub _ _ _,fun hh => ?_⟩
  exact hn ((mem_fibre.mp (hh hi)).2.trans (mem_fibre.mp (hh hj)).2.symm)

variable {F : Type*} [Field F] {y : ι → F} {u : F} {p : ℕ}

theorem sites_same (s : Finset ι) (x : ι → F) (a : F) (h : ∀ i ∈ s, x i = a) :
    sites s x = (X-C a)^s.card := by
  rw [sites,← Finset.prod_const]
  exact Finset.prod_congr rfl (fun i hi => by rw [h i hi])

theorem sites_fibre (s : Finset ι) (x : ι → F) (a : F) :
    sites (fibre s x a) x = (X-C a)^(fibre s x a).card :=
  sites_same _ _ _ (fun _ h => (mem_fibre.mp h).2)

variable [CharP F p]

theorem primitive (q : Polynomial F) (hn : q ≠ 0) (hq : q.natDegree+1 < p) :
    ∃ r : Polynomial F, derivative r = q ∧ r.natDegree = q.natDegree+1 := by
  let r := ∑ i ∈ Finset.range (q.natDegree+1), monomial (i+1) (q.coeff i/(i+1:F))
  have h₀ : derivative r = q := by
    ext i
    rw [coeff_derivative]
    unfold r
    rw [finsetSum_coeff]
    by_cases hi : i ∈ Finset.range (q.natDegree+1)
    · rw [Finset.sum_eq_single_of_mem i hi,coeff_monomial_same]
      · refine div_mul_cancel₀ _ ?_
        rw [← Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff F p]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by rw [Finset.mem_range] at hi; omega)
      intro j _ hj
      simp [coeff_monomial,hj]
    have hj := mt Finset.mem_range.mpr hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]
    rw [Finset.sum_eq_zero,zero_mul]
    intro j hj'
    simp [coeff_monomial,show j ≠ i from fun he => hi (he ▸ hj')]
  have hd : r.natDegree ≤ q.natDegree+1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (Finset.mem_range.mp hi)
  have hl := natDegree_derivative_le r
  rw [h₀] at hl
  have hp : r.natDegree ≠ 0 := by
    intro hz
    exact hn (h₀.symm.trans (derivative_of_natDegree_zero hz))
  exact ⟨r,h₀,by omega⟩

theorem flat_dvd {R : Polynomial F} (hp : derivative R ≠ 0) (hr : R.natDegree < p) {n : ℕ}
    (h : (X-C u)^(n-1) ∣ derivative R) :
    (X-C u)^n ∣ R-C (R.eval u) := by
  by_cases hn : R-C (R.eval u) = 0
  · rw [hn]; exact dvd_zero _
  have hv : (R-C (R.eval u)).IsRoot u := by simp
  have hk := (rootMultiplicity_pos hn).mpr hv
  have hk' : (R-C (R.eval u)).rootMultiplicity u < p :=
    (order_le_degree _ _).trans_lt ((natDegree_sub_le _ _).trans_lt (by simpa using hr))
  have hm := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hv
    (mem_nonZeroDivisors_of_ne_zero (by
      rw [Ne,CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt hk hk'))
  rw [map_sub,derivative_C,sub_zero] at hm
  rw [← le_rootMultiplicity_iff hn]
  have := (le_rootMultiplicity_iff hp).mpr h
  omega

theorem Spread.flat [Fact p.Prime] (h : Spread s y) (hl : s.card ≤ p+1) :
    ∃ R : Polynomial F, R.natDegree = s.card-1 ∧
      ∀ z, sites (fibre s y z) y ∣ R-C (R.eval z) := by
  have hc := h.pair
  by_cases he : s.card = p+1
  · refine ⟨X^p,by simp [he],fun z => ?_⟩
    rw [sites_fibre,eval_pow,eval_X,map_pow,← sub_pow_char]
    apply pow_dvd_pow
    have := h.small z
    omega
  obtain ⟨i,hi,j,hj,hn⟩ := h
  let t := (s.erase i).erase j
  have hj' := Finset.mem_erase.mpr ⟨ne_of_apply_ne y hn.symm,hj⟩
  have hq : (sites t y).natDegree = s.card-2 := by
    rw [sites_degree,show t = (s.erase i).erase j from rfl,Finset.card_erase_of_mem hj',
      Finset.card_erase_of_mem hi]; omega
  obtain ⟨R,hR,hd⟩ := primitive (p := p) (sites t y) (sites_monic _ _).ne_zero (by omega)
  refine ⟨R,by omega,fun z => ?_⟩
  rw [sites_fibre]
  refine flat_dvd (p := p) (hR.trans_ne (sites_monic _ _).ne_zero) (by omega) ?_
  rw [hR]
  have aux (a : ι) (ha : (fibre s y z).erase a ⊆ t) :
      (X-C z)^((fibre s y z).card-1) ∣ sites t y := by
    have hh : sites ((fibre s y z).erase a) y ∣ sites t y :=
      Finset.prod_dvd_prod_of_subset _ _ _ ha
    rw [sites_same _ _ z (fun k hk => (mem_fibre.mp (Finset.mem_of_mem_erase hk)).2)] at hh
    exact dvd_trans (pow_dvd_pow _ (by
      by_cases hz : a ∈ fibre s y z
      · rw [Finset.card_erase_of_mem hz]
      rw [Finset.erase_eq_of_notMem hz]
      exact Nat.sub_le _ _)) hh
  by_cases hi' : y i = z
  · apply aux i
    intro k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_erase.mp hk
    obtain ⟨ht,hy⟩ := mem_fibre.mp hk'
    exact Finset.mem_erase.mpr ⟨fun e => hn (hi'.trans (e ▸ hy.symm)),Finset.mem_erase.mpr ⟨hk,ht⟩⟩
  apply aux j
  intro k hk
  obtain ⟨hk,hk'⟩ := Finset.mem_erase.mp hk
  obtain ⟨ht,hy⟩ := mem_fibre.mp hk'
  exact Finset.mem_erase.mpr ⟨hk,Finset.mem_erase.mpr ⟨fun e => hi' (e ▸ hy),ht⟩⟩

end J2.ClockReduction

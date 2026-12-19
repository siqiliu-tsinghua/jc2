module

public import J2.ThreeEightyNine.EighteenJet

/-! # The fourth square-root coefficient of the order-eighteen point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eighteen
open Polynomial GD Residue

variable {K : Type*} [Field K] [CharZero K]
    {A B T R f g l : K[X]} {u J : K}

omit [CharZero K] in
theorem convolution (p q : Polynomial K) (n : ℕ) :
    (p*q).coeff n = ∑ i ∈ Finset.range (n+1), p.coeff i*q.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i*q.coeff j)]

set_option maxHeartbeats 2400000 in
theorem no_fit {L : K[X]} (h₀ : T.eval 0 = 1) (dt : T.natDegree ≤ 3) (db : B.natDegree = 2)
    (dr : R.natDegree ≤ 3) (dl : L.natDegree ≤ 1)
    (h : B^3-T*R = X^5*L) (g : X^5 ∣ 8*T^2*L-B^4) : False := by
  have ht : T.coeff 0 = 1 := by rwa [coeff_zero_eq_eval_zero]
  have h1 (i : ℕ) : (B*B*B).coeff i-(T*R).coeff i =
      if 5 ≤ i then L.coeff (i-5) else 0 := by
    rw [← coeff_X_pow_mul',← coeff_sub,← h,pow_succ,sq]
  have h2 (i : ℕ) (hi : i < 5) :
      8*(T*T*L).coeff i-((B*B)*(B*B)).coeff i = 0 := by
    have hh := X_pow_dvd_iff.mp g i hi
    rw [coeff_sub,show 8*T^2*L = C 8*(T*T*L) from by rw [map_ofNat];ring,
      coeff_C_mul,show B^4 = (B*B)*(B*B) by ring] at hh
    exact hh
  have hb (i : ℕ) (hi : 2 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hr (i : ℕ) (hi : 3 < i) : R.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hh (i : ℕ) (hi : 3 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hl (i : ℕ) (hi : 1 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  apply incompatible (e := B.coeff 0) (u := B.coeff 1) (v := B.coeff 2)
    (w := R.coeff 0) (x := R.coeff 1) (y := R.coeff 2) (z := R.coeff 3)
    (p := T.coeff 1) (q := T.coeff 2) (r := T.coeff 3) (m := L.coeff 0) (n := L.coeff 1)
  · rw [← db,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < B.natDegree))
  · have hv := h1 0
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination -hv
  · have hv := h1 1
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination -hv
  · have hv := h1 2
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination -hv
  · have hv := h1 3
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination -hv
  · have hv := h1 4
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination -hv
  · have hv := h1 5
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination -hv
  · have hv := h1 6
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination -hv
  · have hv := h2 0 (by decide)
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination hv
  · have hv := h2 1 (by decide)
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination hv
  · have hv := h2 2 (by decide)
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination hv
  · have hv := h2 3 (by decide)
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination hv
  · have hv := h2 4 (by decide)
    norm_num [convolution,Finset.sum_range_succ,ht,hb,hr,hh,hl] at hv
    linear_combination hv

theorem quartic (h : Terminal 2 5 18 5 25 A B f g u J) (hl : Jet 1 2 5 f l) :
    l.coeff 4 ≠ 0 := by
  obtain ⟨s,hs,he⟩ := h.bracket
  have hh := theta_le 5 2 f g
  rw [he,natDegree_C_mul hs,natDegree_X_pow] at hh
  have df : f.natDegree = 7 := by have := h.small.low; have := h.large.low; omega
  have dg : g.natDegree ≤ 18 := by have := h.large.low; omega
  intro hz
  let U := 1+C (l.coeff 1)*X+C (l.coeff 2)*X^2+C (l.coeff 3)*X^3
  have du : U.natDegree ≤ 3 := by unfold U; compute_degree!
  have hu : U.eval 0 = 1 := by simp [U]
  have ha : Agree 5 l U := by
    apply Agree.of_coeff
    intro i hi
    have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
    interval_cases i <;> norm_num [U,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_one,h₀,hz]
  have hd : X^5 ∣ f-U^2 := by
    obtain ⟨M,hM⟩ := ha.pow 2
    obtain ⟨N,hN⟩ := hl.agree
    rw [pow_one] at hN
    exact ⟨M-N,by linear_combination hM-hN⟩
  obtain ⟨V,hV⟩ := hd
  have dV : V.natDegree = 2 := by
    have dh := natDegree_sub_eq_left_of_natDegree_lt (show (U^2).natDegree < f.natDegree by
      rw [natDegree_pow,df]; omega)
    have hn : V ≠ 0 := by intro h; rw [hV,h,mul_zero,natDegree_zero,df] at dh; omega
    rw [hV,natDegree_mul (by simp) hn,natDegree_X_pow,df] at dh
    omega
  have ht : Jet 5 2 25 f g := h.jet
  rw [show f = U^2+X^5*V by linear_combination hV] at ht
  obtain ⟨R,L,dr,dl,h₁,h₂⟩ := fit ht hu du dV dg
  exact no_fit hu du dV dr dl h₁ h₂

theorem detected (h : Terminal 2 5 18 5 25 A B f g u J) :
    ¬ NoResidue (A^2) (X*B) := by
  rintro ⟨R,hr,hdiv⟩
  rw [natDegree_pow,h.da] at hr
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 5 h.rp h.jet.base
  apply quartic h hl
  apply h.missing (R := R) (w := 1) (p := 1) (j := 2) (d := 4)
    (by decide) (by decide) (by decide) rfl rfl _ _ _ hl
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast (show R.natDegree < 2*(2*18) by omega))
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · simpa using hdiv

end J2.ThreeEightyNine.Eighteen

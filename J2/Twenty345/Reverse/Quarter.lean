module

public import J2.Twenty345.Reverse.Bounds

/-! # The zero-height table at slope one quarter cannot support six rows -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {w : Weight} {z : K} {r l a d n : ℕ}
variable {L M : ℕ → K[X]}

omit [CharZero K] [IsAlgClosed K] in
private theorem conflict (hh : ∀ j, X^(23*39)*expand K 4 (M j) = X^(23*j)*L j)
    (ha : ∀ j ≤ 10, At 1380 (L j) ((L j).coeff 1380)) :
    (principalDet L 6).coeff 8280 = 0 := by
  let A := Matrix.of fun r s : Fin 6 => (L (r.val+s.val)).coeff 1380
  have ht (j : ℕ) (hj : (L j).coeff 1380 ≠ 0) : 4 ∣ 483+23*j := by
    have he := congrArg (fun D : K[X] => D.coeff (1380+23*j)) (hh j)
    rw [coeff_X_pow_mul,show 1380+23*j = 483+23*j+23*39 by omega,
      coeff_X_pow_mul,coeff_expand (by decide)] at he
    split at he
    · assumption
    exact (hj he.symm).elim
  have hn : A.det = 0 := by
    by_contra h
    rw [Matrix.det_apply'] at h
    obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hm (i : Fin 6) := ht ((σ i).val+i.val) (Finset.prod_ne_zero_iff.mp
      (right_ne_zero_of_mul hσ) i (Finset.mem_univ i))
    have h₁ := hm 0
    have h₂ := hm 4
    have hn : (σ 0).val ≠ (σ 4).val := fun e => (by decide : (0:Fin 6) ≠ 4)
      (σ.injective (Fin.ext e))
    simp only [Fin.val_zero] at h₁ h₂
    omega
  have he := At.det (A := principal L 6) (G := A)
    (r := fun _ => 1380) (s := fun _ => 0) (fun i j => ha (i.val+j.val) (by omega))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero,hn] at he
  exact he.coeff

theorem quarter (h : Input P Q R f J) (hp : Level (dir 4 1) P 40) : False := by
  have hs : Source (invert 6 40 P) (invert 6 60 Q) 230 345 2 :=
    h.table.source h.source (by decide) (by decide) (by decide)
  have he : 23+1 = 4*6 := rfl
  obtain ⟨hw,hv⟩ := Residue.tilt h.table.first (b := 4) (a := 1) hp he
  have hs' := hs.change (by decide) (by decide : 23*40 ≤ 4*230) hw
  rw [hv] at hs'
  choose T ht using MomentOrder.moment_table h.table (by decide) (by decide)
  obtain ⟨L,t,hh⟩ := tilted h.table ht hp he 9000 5
  have ha (j : ℕ) (hj : j ≤ 10) : At 1380 (L j) ((L j).coeff 1380) := by
    apply at_coeff
    intro i hi
    by_contra hn
    have hl := (t j hj).weight (by decide) ((MomentOrder.ratio_of_source hs').multiply _)
      (by decide) (by omega) hn
    omega
  have hg : (principalDet (reflected T 6 40 60) 6).coeff 897 ≠ 0 := by
    obtain ⟨b,hb,hH⟩ := h.sixth ht
    rw [principalDet,← mirror ht (k := 126) (by decide),principal_indices 5,coeff_reflect,
      revAt_le (by decide)]
    change (principalDet (forward T 40) 6).coeff 39 ≠ 0
    rwa [hH,coeff_C_mul_X_pow,ite_eq_left rfl]
  have hi (j : Fin 6) : j.val ≤ 5 := by omega
  obtain ⟨j,hj,hn⟩ := moved (fun j _ => hh j) hi hi (by decide) hg
  rw [principal_indices 5] at hj
  norm_num at hj
  obtain rfl : j = 8280 := by omega
  exact hn (conflict hh ha)

end J2.Twenty345.Reverse

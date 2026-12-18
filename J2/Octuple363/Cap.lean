module

public import J2.Octuple363.Estimate
public import J2.Minors.RankOne

/-! # Four simultaneous degree bounds for the chart at height nine -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Minors Matrix Residue
variable {K : Type*} [Field K] {M : ℕ → K[X]} {h m k n d N γ E F : ℕ}
    {P Q R : Plane K} {T : ℕ → Plane K} {c : ℤ}

theorem packet_degree [CharZero K] [IsAlgClosed K]
    (t : Residue.Table P Q R m n γ)
    (u : ∀ j, Residue.Table P (y K^j*Q) (T j) m (j+n) γ)
    (hm : 0 < m) (hw : k+(m-1)*γ = n*γ)
    (hs : Packet (invert γ m P) (invert γ n Q) E F c) (hc : c*m ≤ E)
    (he : h*k+((∑ r : Fin h, r.val)+(∑ s : Fin h, s.val))*γ = N)
    (hh : ((h:ℤ)*E+N-d-1-h*F)*m < (h:ℤ)*h*E) :
    (principalDet (forward T m) h).natDegree ≤ d := by
  have hd : (principalDet (forward T m) h).natDegree ≤ N := by
    rw [principalDet,det_apply']
    apply natDegree_sum_le_of_forall_le
    intro σ _
    let A := block (forward T m) (Fin.val : Fin h → ℕ) Fin.val
    have hp : (∏ r, A (σ r) r).natDegree ≤ N := by
      apply (natDegree_prod_le _ _).trans
      refine (Finset.sum_le_sum (g := fun r => k+((σ r).val+r.val)*γ) ?_).trans ?_
      · intro r _
        exact (reflect_entry (u _) (k := k+((σ r).val+r.val)*γ) (by simp only [Nat.add_mul]; omega)).1
      rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_add_distrib,Equiv.sum_comp]
      simpa using he.le
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using hp
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases hn : i ≤ N
  · refine ceiling t u hm hw hs hc (d := h) (fun r => r.isLt.le) (fun s => s.isLt.le)
      (j := N-i) (by rw [he]; omega) ?_
    have ht := mul_le_mul_of_nonneg_right
      (show (h:ℤ)*E+↑(N-i:ℕ)-h*F ≤ (h:ℤ)*E+N-d-1-h*F by omega)
      (show (0:ℤ) ≤ m by omega)
    exact ht.trans_lt hh
  exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))


structure Cap (M : ℕ → K[X]) : Prop where
  first : (M 0).natDegree ≤ 12
  second : (principalDet M 2).natDegree ≤ 25
  third : (principalDet M 3).natDegree ≤ 39
  fourth : (principalDet M 4).natDegree ≤ 53

theorem cap [CharZero K] [IsAlgClosed K]
    (t : Residue.Table P Q R 756 792 4)
    (u : ∀ j, Residue.Table P (y K^j*Q) (T j) 756 (j+792) 4)
    (hs : Packet (invert 4 756 P) (invert 4 792 Q) 2772 2904 2) :
    Cap (forward T 756) := by
  have h (l d : ℕ) (hh : ((↑(l+1:ℕ):ℤ)*2772 + ↑((l+1)*148+(l+1)*l*4) - d - 1 -
        ↑(l+1:ℕ)*2904)*756 < (↑(l+1:ℕ):ℤ)*↑(l+1:ℕ)*2772) :
      (principalDet (forward T 756) (l+1)).natDegree ≤ d :=
    packet_degree t u (by decide) (k := 148) (by decide) hs (by decide)
      (N := (l+1)*148+(l+1)*l*4) (by rw [principal_indices]) hh
  refine ⟨?_,h 1 _ (by decide),h 2 _ (by decide),
    h 3 _ (by decide)⟩
  simpa [principalDet,Matrix.det_fin_one,block] using h 0 12 (by decide)

end J2.Octuple363

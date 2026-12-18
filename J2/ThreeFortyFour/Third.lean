module

public import J2.Minors.Leading
public import J2.Minors.Reflect

/-! # The third principal minor for a slope of one third in degree 342 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q R : Plane K} {F : K[X]} {J : K}

theorem third_initial {M : ℕ → K[X]}
    (hz : ∀ i j, j ≤ 4 → 3*i < 18+j → (M j).coeff i = 0)
    (ha : (M 0).coeff 6 ≠ 0) (hb : (M 3).coeff 7 ≠ 0) :
    X^20 ∣ (block M (Fin.val : Fin 3 → ℕ) Fin.val).det ∧
      (block M (Fin.val : Fin 3 → ℕ) Fin.val).det.coeff 20 ≠ 0 := by
  let w : Fin 3 → ℕ := fun i => i.val/2
  let A := Matrix.of fun r s : Fin 3 => (M (r.val+s.val)).coeff (6+w r+w s)
  have hw (r s : Fin 3) :
      At (6+w r+w s) (M (r.val+s.val)) (A r s) := by
    have hd : X^(6+w r+w s) ∣ M (r.val+s.val) := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      exact hz _ _ (by omega) (by unfold w at hi; omega)
    obtain ⟨D,he⟩ := hd
    refine ⟨D,he,?_⟩
    change D.eval 0 = (M (r.val+s.val)).coeff (6+w r+w s)
    rw [he]
    simpa only [zero_add,coeff_zero_eq_eval_zero] using (coeff_X_pow_mul D (6+w r+w s) 0).symm
  have h := At.det (A := block M (Fin.val : Fin 3 → ℕ) Fin.val)
    (G := A) (r := fun r => 6+w r) (s := w) hw
  rw [show (∑ r, (6+w r))+(∑ s, w s) = 20 by simp [w,Fin.sum_univ_succ]] at h
  refine ⟨?_,h.coeff.trans_ne ?_⟩
  · obtain ⟨g,hg,_⟩ := h
    exact ⟨g,hg⟩
  rw [Matrix.det_fin_three]
  norm_num [A,w,hz 6 1 (by decide) (by decide),hz 6 2 (by decide) (by decide),ha,hb]

variable [CharZero K] [IsAlgClosed K]

theorem third_bound {T : ℕ → Plane K} (h : Poles.Data 2 3 6 2 30 4 P Q R F J)
    (hT : ∀ j, Residue.Table P (y K^j*Q) (T j) 60 (j+90) 4)
    (hz : ∀ i j, j ≤ 4 → 3*i < 18+j → (forward T 60 j).coeff i = 0)
    (h₀ : (forward T 60 0).coeff 6 ≠ 0)
    (h₃ : (forward T 60 3).coeff 7 ≠ 0) : False := by
  have ht : Residue.Table P Q R 60 90 4 := h.table
  have hs : Source (invert 4 60 P) (invert 4 90 Q) 228 342 2 :=
    ht.source h.source (by decide) (by decide) (by decide)
  apply (third_initial hz h₀ h₃).2
  exact Minors.ceiling ht hT (by decide) (k := 124) (by decide)
    (MomentOrder.ratio_of_source hs) (by decide) (d := 2)
    (fun r => by omega) (fun s => by omega)
    (j := 376) (by simp [Fin.sum_univ_succ]) (by decide)

end J2.ThreeFortyFour

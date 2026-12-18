module

public import J2.Octuple363.Conditions

/-! # A normalized witness with two nonzero coefficients -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial Poles Residue
open scoped Classical

open Fold (Series Kernel jacWeight scale)
variable {K : Type*} [Field K] {F G W : Series K} {k m n d t : ℕ}
variable {P Q R : Plane K} {u v : ℕ} {a : K} {L : ℕ → Plane K}
variable {b J : K}

theorem bracket_scale (F G : Series K) (a c : K) (k m : ℕ) :
    bracket (fun i j => a*F i j) (fun i j => c*G i j) k m = bracket F G k m*(a*c) := by
  simp only [bracket,Fold.row,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

variable [CharZero K] [IsAlgClosed K]

theorem Board.scheme (h : Board P Q b J) :
    ∃ T : Charts K, Scheme T ∧ T 0 5 0 ≠ 0 ∧ T 0 1 4 ≠ 0 := by
  obtain ⟨V,w,hv⟩ := h.prepared
  choose! U hU using fun n (hn : n ≤ 4) => w.patch hn (le_refl _)
  let A := MvPolynomial.C ((b⁻¹)^7)*P
  let B := MvPolynomial.C ((b⁻¹)^11)*V
  have ha : Lower 56 A := w.tie.first.C_mul _
  have hb : Lower 88 B := w.tie.second.C_mul _
  obtain ⟨a,hg⟩ := w.laws hU A B
  let T := chartList A B (normalize b U) a
  have e : T 0 = fun i j => (b⁻¹)^7*read 56 P i j := by
    rw [show T 0 = _ from chart_first A B _ a]
    funext i j
    exact read_scale _ _
  have f : T 1 = fun i j => (b⁻¹)^11*read 88 V i j := by
    rw [show T 1 = _ from chart_second A B _ a]
    funext i j
    exact read_scale _ _
  have hn := pow_ne_zero 7 (inv_ne_zero w.bn)
  refine ⟨T,⟨?_,?_,?_,?_,?_,?_,hg⟩,?_,?_⟩
  · simp only [e,w.column.1, ← mul_pow,inv_mul_cancel₀ w.bn,one_pow]
  · simp only [f,w.column.2.1, ← mul_pow,inv_mul_cancel₀ w.bn,one_pow]
  · exact fun _ _ _ hm => chart_sparse (show entry B 32 1 = 0 by
      dsimp only [B]; rw [entry_scale,hv,mul_zero]) hm
  · intro k m _ hh
    rw [e,f,bracket_scale,w.jac,ite_eq_right hh,zero_mul]
  · exact fun _ ht ht' _ _ hc => chart_link ha hb ht ht' hc
  · intro n hl hu k m hc
    apply chart_divide ha hl hu hc
    · exact ((hU n hu).heavy.C_mul _).mono (by push_cast; omega)
    exact normalize_divide (hU n hu).close _
  · rw [e]; exact mul_ne_zero hn w.top
  rw [e]; exact mul_ne_zero hn w.column.2.2

end J2.Octuple363

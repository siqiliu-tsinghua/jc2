module

public import J2.Twin107.Reduction

/-! # Read a common jet for the three even entries at one root -/

@[expose] public section
noncomputable section
namespace J2.Twin107
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R H : Plane K} {z b v J u : K}
    {f g A B F W : K[X]} {i j m k l : ℕ} {p : Fin 2 → K}

variable [CharZero K] [IsAlgClosed K]

theorem angle (h : EndForm 2 3 9 2 A B u J) (hj : J ≠ 0) (hb : b ≠ 0) :
    ∃ r : ℕ → K, delta r ≠ 0 ∧ ∀ {l i : ℕ} {v : K}, 2*i = 10+l → i ≤ 7 →
      Amplitude A (C b*(X^l*B)) v → v = r i := by
  obtain ⟨f,g,t⟩ := h.compress hj (by decide) (by decide) (by decide) (q := 22) rfl
  obtain ⟨a,ha,he⟩ := t.bracket
  have hc : Ninefold.Corner f g a :=
    ⟨by have := t.small.low; omega,by have := t.large.low; omega,
      (coeff_zero_eq_eval_zero _).symm.trans t.small.base,
      (coeff_zero_eq_eval_zero _).symm.trans t.large.base,ha,he⟩
  obtain ⟨L,hL,hn⟩ := determinant hc
  let d := b*(u^3/u^2)
  have hd : d ≠ 0 := mul_ne_zero hb (div_ne_zero (pow_ne_zero _ t.unit) (pow_ne_zero _ t.unit))
  refine ⟨fun i => d*L.coeff i,?_,?_⟩
  · rw [show delta (fun i => d*L.coeff i) = d^3*delta L.coeff by unfold delta; ring]
    exact mul_ne_zero (pow_ne_zero _ hd) hn
  intro l i v hi hi' hv
  have hr := hv.scale b⁻¹
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul] at hr
  have hh := hr.compressed h.da
    (natDegree_mul_le.trans (by rw [natDegree_X_pow,h.db])) (by decide) (by omega : 0 < i)
    (by omega : 2*9+2*i = l+3*9+1) t.bp (pow_ne_zero _ t.unit)
    t.small.eqn (t.large.shift t.db.le l).eqn (hL.lower (by omega))
  simpa only [d,mul_assoc,mul_inv_cancel_left₀ hb] using congrArg (b * ·) hh

end J2.Twin107

module

public import J2.Eightfold.Direct

/-! # Combining local estimates at several horizontal centres -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q T : Plane K} {r s A b n k : ℕ}

/-- A local upper bound at every heavy centre. The numerator must be
nonzero, and the order of the primitive at the centre may be at most
the multiplicity of that centre divided by the common weight n. -/
def PoleLimit (P Q : Plane K) (m n d : ℕ) :=
  ∀ {R : Plane K} {L : Polynomial K}, Top (axis 1) P m → Fraction P Q m L R →
    L*slice P m ≠ 0 → slice R (m-1) ≠ 0 ∧
    n*(L*slice P m).rootMultiplicity 0 ≤ n*((slice R (m-1)).rootMultiplicity 0+1)+d

theorem Horizontal.uniform_poles (h : Horizontal P Q T r s A b)
    (hb : k*b ≤ A) (hk : n+A < n*k)
    (test : ∀ t : K, b < (row T).rootMultiplicity t →
      PoleLimit (translateX t P) (translateX t Q) (r*b) n ((row T).rootMultiplicity t)) :
    False := by
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨m,R,hr⟩ := fraction hp.bound (Nat.mul_pos h.data.left_pos h.pos) hq.bound
  have ha := pow_ne_zero m h.top_orders.1
  have hd := mul_ne_zero ha h.top_orders.1
  have local_bound (t : K) (ht : b < (row T).rootMultiplicity t) :
      slice R (r*b-1) ≠ 0 ∧ n*((slice P (r*b))^m*slice P (r*b)).rootMultiplicity t ≤
        n*((slice R (r*b-1)).rootMultiplicity t+1)+(row T).rootMultiplicity t := by
    have ht' := h.translate t
    have hv := test t ht (ht'.minimal.horizontal ht'.left) (hr.translate t)
    rw [slice_translateX,slice_translateX,← mul_comp] at hv
    obtain ⟨hn,hx⟩ := hv (mt comp_X_add_C_eq_zero_iff.mp hd)
    have hu : slice R (r*b-1) ≠ 0 := fun e => hn (comp_X_add_C_eq_zero_iff.mpr e)
    rw [order_comp hd (by simp),order_comp hu (by simp),eval_add,eval_X,eval_C,zero_add] at hx
    exact ⟨hu,hx⟩
  obtain ⟨z,hz⟩ := h.heavy
  obtain ⟨t,ht,he⟩ := h.large_pole hr ha (local_bound z hz).1 hb hk
  exact he.not_ge (local_bound t ht).2

end J2

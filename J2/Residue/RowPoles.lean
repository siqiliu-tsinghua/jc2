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

theorem Horizontal.weighted_poles {p : ℕ} (h : Horizontal P Q T r s A b)
    (hb : k*b ≤ A) (hk : n+p*A < n*k)
    (test : ∀ t : K, b < (row T).rootMultiplicity t →
      PoleLimit (translateX t P) (translateX t Q) (r*b) n (p*(row T).rootMultiplicity t)) :
    False := by
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨m,R,hr⟩ := fraction hp.bound (Nat.mul_pos h.data.left_pos h.pos) hq.bound
  have ha := pow_ne_zero m h.top_orders.1
  have hd := mul_ne_zero ha h.top_orders.1
  have local_bound (t : K) (ht : b < (row T).rootMultiplicity t) :
      slice R (r*b-1) ≠ 0 ∧ n*((slice P (r*b))^m*slice P (r*b)).rootMultiplicity t ≤
        n*((slice R (r*b-1)).rootMultiplicity t+1)+p*(row T).rootMultiplicity t := by
    have ht' := h.translate t
    have hv := test t ht (ht'.minimal.horizontal ht'.left) (hr.translate t)
    rw [slice_translateX,slice_translateX,← mul_comp] at hv
    obtain ⟨hn,hx⟩ := hv (mt comp_X_add_C_eq_zero_iff.mp hd)
    have hu : slice R (r*b-1) ≠ 0 := fun e => hn (comp_X_add_C_eq_zero_iff.mpr e)
    rw [order_comp hd (by simp),order_comp hu (by simp),eval_add,eval_X,eval_C,zero_add] at hx
    exact ⟨hu,hx⟩
  obtain ⟨z,hz⟩ := h.heavy
  have hn := (local_bound z hz).1
  have hl := h.infinity hr ha hn (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hk)) hb
  obtain ⟨hp,hd,ho⟩ := h.top_orders
  have hm := Nat.mul_pos h.data.left_pos h.pos
  have he := hr.exact_of_keller (h.minimal.horizontal h.left) hm hp h.minimal.keller
  have hv := he.weighted_degree hn (pow_ne_zero p h.ne) n (by
    intro t
    rw [order_pow h.ne]
    rcases lt_or_ge b ((row T).rootMultiplicity t) with ht|ht
    · exact (local_bound t ht).2
    obtain ⟨_,_,hj⟩ := h.minimal.keller
    obtain ⟨_,hc⟩ := h.clock
    have hs := hc.no_resonance t
    rw [one_mul] at hs
    have hi := hr.finite (h.minimal.horizontal h.left).bound hj hp hn (z := t)
      (by rw [ho]; exact Nat.mul_lt_mul_of_pos_left (by omega) h.data.left_pos)
    rw [rootMultiplicity_mul (mul_ne_zero ha hp)]
    exact (Nat.mul_le_mul_left _ (hi.trans (Nat.le_succ _))).trans (Nat.le_add_right _ _))
  have hu := Nat.mul_le_mul_left n hl
  rw [mul_add] at hu
  rw [mul_add,mul_one,natDegree_pow,h.degree] at hv
  omega

theorem Horizontal.uniform_poles (h : Horizontal P Q T r s A b)
    (hb : k*b ≤ A) (hk : n+A < n*k)
    (test : ∀ t : K, b < (row T).rootMultiplicity t →
      PoleLimit (translateX t P) (translateX t Q) (r*b) n ((row T).rootMultiplicity t)) :
    False := by
  exact h.weighted_poles hb (p := 1) (by simpa using hk) (by simpa using test)

end J2

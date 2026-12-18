module

public import J2.Octuple363.Slice

/-! # The Laurent quotient of the two columns to order three n plus two -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T G S : Plane K} {z b u v t J a : K}
    {f g p q : K[X]} {i j k l m n d h α β : ℕ} {M : ℕ → K[X]}

private theorem divide (hb : b ≠ 0) (hn : n ≤ 4) (hi : i < 3*n+3)
    (h : Bound (inward 4 11) R (-(4*↑(168*n:ℕ)+(32+32*n))))
    (g : Bound (inward 3 1) (center (-b) R) (-(3*↑(21*n:ℕ)+3*n))) :
    ∃ f, coeffX R i = X^(168*n)*(X+C b)^(21*n)*f ∧
    Bound (inward 4 11) (x K^i*vertical f) (-(32+32*n)) ∧
    Bound (inward 3 1) (center (-b) (x K^i*vertical f)) (-(3*n)) := by
  have h₁ : X^(168*n) ∣ coeffX R i := row_dvd (α := 4) (β := 11) h (by
    intro j hj; push_cast; omega)
  have h₂ : X^(21*n) ∣ coeffX (center (-b) R) i := row_dvd (α := 3) (β := 1) g (by
    intro j hj; push_cast; omega)
  have h₂' : (X+C b)^(21*n) ∣ coeffX R i := by
    obtain ⟨p,hp⟩ := h₂
    have hf := congrArg (fun q : K[X] => q.comp (X+C b)) hp
    simp only [coeffX_center,comp_assoc,add_comp,X_comp,C_comp,neg_comp,map_neg,add_neg_cancel_right,
      comp_X,mul_comp,pow_comp] at hf
    exact ⟨_,hf⟩
  have hc := coprime_linear (v := X+C b) (z := 0) (by simp [hb])
  rw [map_zero,sub_zero] at hc
  obtain ⟨f,hf⟩ := hc.pow.mul_dvd h₁ h₂'
  refine ⟨f,hf,row_bound (α := 4) (β := 11) h hf (by simp [hb]),?_⟩
  rw [map_mul,map_pow,center_vertical,show center (-b) (x K) = x K from subst_x _ _]
  apply row_bound (α := 3) (β := 1) (i := i) g (g := (X+C (-b))^(168*n))
  · rw [coeffX_center,hf,mul_comp,mul_comp,pow_comp,pow_comp,add_comp,X_comp,C_comp,
        map_neg,neg_add_cancel_right,mul_comm _ (X^(21*n))]
  simp [hb]

structure Patch (P Q W : Plane K) (b : K) (n i : ℕ) : Prop where
  heavy : Bound (inward 4 11) W (-(32+32*n))
  light : Bound (inward 3 1) (center (-b) W) (-(3*n))
  close : x K^i ∣ y K^8*Q^(2*n)-P^(3*n)*W

variable [CharZero K] [IsAlgClosed K]

theorem Board.patch (h : Board P Q b J) (hn : n ≤ 4) (hi : i ≤ 3*n+3) :
    ∃ W, Patch P Q W b n i := by
  induction i with
  | zero => exact ⟨0,bound_zero _ _,by rw [map_zero]; exact bound_zero _ _,by simp⟩
  | succ i ih =>
    obtain ⟨W,w⟩ := ih (by omega)
    let R := y K^8*Q^(2*n)-P^(3*n)*W
    have ht := h.tie
    have hl : Bound (inward 4 11) R (-(4*↑(168*n:ℕ)+(32+32*n))) := by
      refine (Bound.mono (((bound_y K (inward 4 11)).pow 8).mul (ht.second.pow (2*n))) ?_).sub
        (((ht.first.pow (3*n)).mul w.heavy).mono ?_) <;>
        norm_num [inward,dir] <;> omega
    have hg : Bound (inward 3 1) (center (-b) R) (-(3*↑(21*n:ℕ)+3*n)) := by
      dsimp only [R]
      simp only [map_sub,map_mul,map_pow]
      refine (Bound.mono ((nonpos _ 3 1).mul (h.oq.pow (2*n))) ?_).sub
        (((h.op.pow (3*n)).mul w.light).mono ?_) <;> push_cast <;> omega
    obtain ⟨f,hf,h₁,h₂⟩ := divide h.bn hn hi hl hg
    refine ⟨W+x K^i*vertical f,w.heavy.add h₁,by rw [map_add]; exact w.light.add h₂,
      last_step w.close ?_⟩
    rw [map_pow,h.first,← pow_mul,mul_pow,← pow_mul,mul_comm _ (X^_)]
    rw [show 7*(3*n) = 21*n by ring,show 8*(21*n) = 168*n by ring]
    exact hf

end J2.Octuple363

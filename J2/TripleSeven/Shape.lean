module

public import J2.TripleSeven.Regular

/-! # Two degree bounds and the parity of both translated outputs -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open MvPolynomial Cover OneForty Residue Sixfold

variable {K : Type*} [Field K] {P Q : Plane K} {a t b c d J D E : K} {e r s : ℕ}

def trim (d : K) := y K-C d*x K^3

structure Shape (P : Plane K) (e : ℕ) (d : K) : Prop where
  degree : Bound ordinary P e
  parity : Congruent P 2 e
  reg : Bound (inward 5 1) (subst (x K) (trim d) P) (-(↑(5*(e/5):ℕ):ℤ))
  lead : entry P 0 e ≠ 0

structure Table (r s : ℕ) (P Q : Plane K) (c d t D E J : K) : Prop where
  left : Shape P r d
  right : Shape Q s d
  source : localJac r s P Q = C J*(motion t c d^2 + C D*x K^14 + C E*x K^16)

structure Actual (r s : ℕ) (P Q : Plane K) (c d t D E J : K) : Prop
    extends Table r s P Q c d t D E J where
  ratio : Ratio r s
  jn : J ≠ 0
  en : E ≠ 0

theorem Region.lead (h : Region P e) : entry (turn e P) 0 e ≠ 0 := by
  suffices he : entry (turn e P) 0 e = entry P e (e*3) by rw [he]; exact h.corner
  rw [turn,entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hw := h.turnBound i hi
  rw [reindex_monomial,coeff_monomial,coeff_monomial]
  have ht : idx ((e:ℤ)-wt (mixed (-2) (-7)) i).toNat (i 0) = idx 0 e ↔ i = idx e (e*3) := by
    rw [idx_eq_iff,wt_mixed]
    rw [wt_mixed] at hw
    constructor
    · rintro ⟨h₁,h₂⟩
      exact exp_ext (by rw [idx_left,h₂]) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      rw [show (e:ℤ)-((-2:ℤ)*↑(e*3:ℕ) - (-7:ℤ)*e) = 0 by push_cast; ring]; rfl
  simp only [ht]

theorem Region.parity (h : Region P e) (t c d : K) :
    Congruent (subst (x K) (motion t c d) (turn e P)) 2 e := by
  have hp : Congruent (turn e P) 2 e := by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := reindex_hit hi
    rw [idx_left,idx_right,wt_mixed]
    have hw := h.inner m hm
    rw [wt_dir] at hw
    unfold Nat.ModEq
    omega
  have hh := ((hp.shift (.inr (by decide : 3 ≡ 1 [MOD 2])) (z := d)).shift
    (.inr (by decide : 5 ≡ 1 [MOD 2])) (z := c)).shift (.inr (by decide : 7 ≡ 1 [MOD 2])) (z := -t)
  simpa only [subst_subst,shiftY,map_mul,map_add,map_pow,subst_x,subst_y,subst_C,map_neg,
    neg_mul,← sub_eq_add_neg,motion] using hh

theorem Region.trimmed (h : Region P e) (t c d : K) (he : e = 5 ∨ e = 7 ∨ e = 12 ∨ e = 14) :
    Bound (inward 5 1) (subst (x K) (trim d) (subst (x K) (motion t c d) (turn e P)))
      (-(↑(5*(e/5):ℕ):ℤ)) := by
  have hb : Bound (inward 5 1) (turn e P) (-(↑(5*(e/5):ℕ):ℤ)) := by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := reindex_hit hi
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h.turnBound _ hm)),wt_mixed]
    have hw := h.inner m hm
    rw [wt_dir] at hw
    omega
  have hi : subst (x K) (trim d) (motion t c d) = y K - C t*x K^7 + C c*x K^5 := by
    simp only [trim,motion,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C]
    ring
  rw [subst_subst,subst_x,hi]
  exact hb.subst (bound_x _ _) (((bound_y _ _).sub ((((bound_x _ _).pow 7).C_mul _).mono
    (by decide))).add ((((bound_x _ _).pow 5).C_mul _).mono (by decide)))

theorem Side.shape [CharZero K] (h : Side P e a t b c d) (ha : a ≠ 0)
    (he : e = 5 ∨ e = 7 ∨ e = 12 ∨ e = 14) {q : K} {U V L : Plane K}
    (hu : Last.Test 2 a t b c d q U V L) :
    Shape (subst (x K) (motion t c (Last.tail a t b c d)) (turn e (result a t b e P)))
      e (Last.tail a t b c d) := by
  have g := h.region ha (by omega)
  refine ⟨?_,g.parity _ _ _,g.trimmed _ _ _ he,?_⟩
  · intro i hi
    have hw := h.regular ha (by omega) hu i hi
    rw [wt_dir] at hw
    rw [wt_ordinary,degree_pair]
    omega
  · simpa [entry,← border_coeff,border_subst,motion] using g.lead

theorem Input.turn_source [CharZero K] (h : Input r s P Q a t b c d J) :
    localJac r s (turn r (result a t b r P)) (turn s (result a t b s Q)) =
      C (-J)*(x K^16 + C (β a b)*x K^14 + C (a^2)⁻¹*y K^2) := by
  have hr : 0 < r ∧ 0 < s := by have := h.ratio; unfold Ratio at this; omega
  have he := reindex_mixed (h.left.region h.an hr.1).turnBound
    (h.right.region h.an hr.2).turnBound
  have hm : -((-2:ℤ):Plane K)*y K*jac (result a t b r P) (result a t b s Q) =
      monomial (idx 0 2) (-J) + monomial (idx 0 1) ((-J)*β a b) +
      monomial (idx 2 1) ((-J)*(a^2)⁻¹) := by
    have hv : ((2:ℕ):K) * (-J/(2:ℕ)) = -J := by push_cast; ring
    rw [h.source,monomial_pair,monomial_pair,monomial_pair]
    simp only [offset,idx_left,idx_right,map_mul,Int.cast_neg,Int.cast_ofNat]
    have hw := congrArg (C (σ := Fin 2)) hv
    rw [map_mul,map_natCast] at hw
    push_cast at hw
    linear_combination y K*(y K + C (β a b) + C (a^2)⁻¹*x K^2)*hw
  rw [hm,map_add,map_add,show (r:ℤ)+s+(-7) = 12 by have := h.ratio.sum; omega,
    reindex_term,reindex_term,reindex_term] at he
  refine he.trans ?_
  simp only [wt_mixed,idx_left,idx_right]
  change C (-J)*(x K^16*y K^0)+C (-J*β a b)*(x K^14*y K^0)+
    C (-J*(a^2)⁻¹)*(x K^0*y K^2) = _
  rw [map_mul,map_mul,pow_zero,pow_zero]
  ring

theorem Input.actual [CharZero K] (h : Input r s P Q a t b c d J) :
    ∃ (F G : Plane K) (u v w D E j : K), Actual r s F G u v w D E j := by
  obtain ⟨q,U,V,L,hv⟩ := Last.prepare a t b c d 2
  let k := Last.tail a t b c d
  let A := a^2
  have hn : A ≠ 0 := pow_ne_zero _ h.an
  have hi := h.ratio
  unfold Ratio at hi
  refine ⟨_,_,c,k,t,β a b*A,A,-J*A⁻¹,
    ⟨h.left.shape h.an (by omega) hv,h.right.shape h.an (by omega) hv,?_⟩,
    h.ratio,by simp [h.jn,hn],hn⟩
  have hD : pderiv 1 (motion t c k) = 1 := by simp [motion,x,y]
  rw [localJac_subst_y,hD,mul_one,h.turn_source]
  simp only [map_mul,map_add,map_pow,subst_x,subst_y,subst_C]
  have hc : C A⁻¹*C A = (1:Plane K) := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  change C (-J)*(x K^16+C (β a b)*x K^14+C A⁻¹*motion t c k^2) = _
  linear_combination -(C (-J)*(x K^16+C (β a b)*x K^14))*hc

end J2.TripleSeven

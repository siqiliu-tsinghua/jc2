module

public import J2.Twelve375.Lift

/-! # Transport of the nonzero double branch under complementary degree -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable {M N : ℤ}

theorem twice (h : Bound ordinary P M) : turn M (turn M P) = P := by
  rw [P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have ht := h _ hd
  rw [wt_ordinary,degree_pair] at ht
  rw [turn_monomial,turn_monomial,wt_ordinary,wt_ordinary,degree_pair,degree_pair,idx_left,idx_right]
  rw [show (M-↑(d 0+(M-↑(d 0+d 1:ℕ)).toNat:ℕ)).toNat = d 1 by omega,idx_eta]

theorem turn_ne (h : Bound ordinary P M) (hn : border P ≠ 0) : border (turn M P) ≠ 0 := by
  intro he
  have h₀ := turn_border (he.trans (map_zero border).symm) M
  rw [twice h,map_zero,map_zero] at h₀
  exact hn h₀

theorem raise (h : Bound ordinary P N) (hm : N ≤ M) :
    turn M P = turn N P*y K^(M-N).toNat := by
  rw [P.as_sum,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have ht := h _ hd
  rw [turn_monomial,turn_monomial,monomial_pair,monomial_pair,idx_left,idx_left,idx_right,idx_right,
    show (M-wt ordinary d).toNat = (N-wt ordinary d).toNat+(M-N).toNat by omega,pow_add]
  ring

theorem turned_x : turn 1 (x K) = x K := by simpa using turn_term 1 1 0 (1:K)

theorem turned_y (z : K) : turn 1 (y K+C (-z)) = 1+C (-z)*y K := by
  have hy : turn 1 (y K) = 1 := by simpa using turn_term 1 0 1 (1:K)
  have hc : turn 1 (C (-z)) = C (-z)*y K := by simpa using turn_term 1 0 0 (-z)
  rw [map_add,hy,hc]

theorem turn_away (h : Bound ordinary P M) (hz : z ≠ 0)
    (hp : Bound (inward 2 3) (center z P) N) :
    Bound (inward 2 3) (center z⁻¹ (turn M P)) N := by
  have hb : Bound ordinary (center z P) M := h.subst (bound_x K _) (bound_center (by decide) z)
  have he : center (-z) (center z P) = P := by simp [center,subst_subst,add_assoc]
  rw [← he,(center z P).as_sum,map_sum,map_sum,map_sum]
  apply bound_sum
  intro d hd
  have ht := hb _ hd
  have hf := hp _ hd
  rw [wt_pair] at ht hf
  have hx : Bound ordinary (x K) 1 := bound_x _ _
  have hy : Bound ordinary (y K+C (-z)) 1 := bound_center (w := ordinary) (by decide) _
  have hm : ↑(d 0)* (1:ℤ)+↑(d 1)*1 ≤ M := ht
  simp only [monomial_pair,center,map_mul (subst _ _),map_pow (subst _ _),subst_C,subst_x,subst_y]
  rw [turn_C_mul,raise ((hx.pow _).mul (hy.pow _)) hm,(hx.pow _).turn_mul (hy.pow _),
    hx.turn_pow,hy.turn_pow,turned_x,turned_y]
  simp only [map_mul,map_pow,map_add,subst_x,subst_y,subst_C,map_one]
  rw [show 1+C (-z)*(y K+C z⁻¹) = C (-z)*y K by
    rw [mul_add,← map_mul,neg_mul,mul_inv_cancel₀ hz,map_neg,map_neg,map_one]; ring]
  exact (((((bound_x K _).pow _).mul (((bound_y K _).C_mul _).pow _)).mul
    (nonpos _ 2 3)).C_mul _).mono (by rw [add_zero]; exact hf)

def Jet.out (t : Jet K) (k : ℕ) (P : Plane K) := turn (↑(3*k:ℕ)) (t.flipped k P)

theorem Window.high (h : Window P k z) (t : Jet K)
    (hb : Bound ordinary (t.flipped k P) (↑(3*k:ℕ))) :
    Bound (dir 1 2) (t.out k P) (↑(4*k:ℕ)) := by
  have hw : Bound (inward 2 1) (t.flipped k P) (-↑(2*k:ℕ)) :=
    h.raw_bound.subst (bound_x K _) t.shifted
  intro d hd
  obtain ⟨u,hu,rfl⟩ := turn_hit hd
  have ht := hb _ hu
  have hv := hw _ hu
  rw [wt_ordinary,degree_pair] at ht
  rw [wt_inward] at hv
  rw [wt_dir,idx_left,idx_right,wt_ordinary,degree_pair]
  omega

theorem Window.nonzero (h : Window P k z) (t : Jet K)
    (hb : Bound ordinary (t.flipped k P) (↑(3*k:ℕ))) : border (t.out k P) ≠ 0 := by
  apply turn_ne hb
  change border (subst (x K) t.liftY (raw k P)) ≠ 0
  simpa [border_subst,Jet.liftY] using h.raw_ne

end J2.Twelve375

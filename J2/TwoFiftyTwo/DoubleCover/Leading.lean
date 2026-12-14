module

public import J2.TwoFiftyTwo.DoubleCover.Scale
public import J2.GD.Jet.Quotient

/-! # The leading square and cube share a monic cubic with a simple zero -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {a b c d t D E J : K} {f g : K[X]}

theorem edge_degree {n : ℕ} (h : OneNinetySix.Shape P n c d) (hp : entry P 0 n = 1) :
    (border P).natDegree = n ∧ (border P).Monic := by
  have he : (border P).coeff n = 1 := by rw [border_coeff]; exact hp
  have hd : (border P).natDegree = n := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (le_natDegree_of_ne_zero (he.trans_ne one_ne_zero))
    intro j hj
    rw [border_coeff]
    exact h.off (by omega)
  exact ⟨hd,by rw [Monic,leadingCoeff,hd,he]⟩

def cubic (a b : K) := (X : K[X])^3+C a*X^2+C b*X

structure Head (P Q : Plane K) (f : K[X]) : Prop where
  monic : f.Monic
  degree : f.natDegree = 3
  simple : f.rootMultiplicity 0 = 1
  left : border P = f^2
  right : border Q = f^3

theorem Head.split (h : Head P Q f) :
    ∃ a b : K, b ≠ 0 ∧ f = cubic a b := by
  have he := h.simple
  rw [row_order_zero] at he
  have ha : f.coeff 0 = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  have hb : f.coeff 1 ≠ 0 := by
    rw [← he]
    exact coeff_natTrailingDegree_ne_zero.mpr h.monic.ne_zero
  have hc : f.coeff 3 = 1 := by rw [← h.degree]; exact h.monic.coeff_natDegree
  refine ⟨f.coeff 2,f.coeff 1,hb,?_⟩
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow,h.degree]
  simp only [cubic,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,
    pow_one,ha,hc,map_zero,map_one,one_mul]
  ring

variable [CharZero K]

theorem UnitPair.head (h : UnitPair P Q c d t D E J) :
    ∃ f, Head P Q f := by
  obtain ⟨hp,mp⟩ := edge_degree h.left h.p
  obtain ⟨_,mq⟩ := edge_degree h.right h.q
  have rel : RowRel 2 3 (border P) (border Q) := by
    have hh := congrArg border h.source
    rw [border_localJac] at hh
    unfold RowRel
    norm_num at hh ⊢
    apply mul_left_cancel₀ (show (3:K[X]) ≠ 0 by norm_num)
    linear_combination hh
  obtain ⟨k,_,hk⟩ := rel.proportional (by decide) mp.ne_zero mq.ne_zero (by rw [hp];decide)
  change border Q^2 = C k * border P^3 at hk
  have hv := congrArg leadingCoeff hk
  rw [leadingCoeff_mul,leadingCoeff_C,(mp.pow _).leadingCoeff,(mq.pow _).leadingCoeff,
    mul_one] at hv
  rw [← hv,map_one,one_mul] at hk
  have hd : border P^2 ∣ border Q^2 := by rw [hk]; exact pow_dvd_pow _ (by decide)
  obtain ⟨f,hf⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd
  have hl : border P = f^2 := by
    rw [hf,mul_pow,pow_succ (border P) 2] at hk
    exact (mul_left_cancel₀ (pow_ne_zero _ mp.ne_zero) hk).symm
  have hm : f.Monic := by
    rw [hf,Monic,leadingCoeff_mul,mp.leadingCoeff,one_mul] at mq
    exact mq
  refine ⟨f,hm,?_,?_,hl,by rw [hf,hl]; ring⟩
  · rw [hl,natDegree_pow] at hp
    omega
  have ho : (border P).natTrailingDegree = 2 := by
    have hh : (border P).coeff 2 ≠ 0 := by rw [border_coeff];exact h.corner
    refine le_antisymm (natTrailingDegree_le_of_ne_zero hh) ?_
    have hv := coeff_natTrailingDegree_ne_zero.mpr mp.ne_zero
    by_contra! hn
    rw [border_coeff] at hv
    exact hv (h.left.bottom (by omega))
  rw [← row_order_zero,hl,order_pow hm.ne_zero] at ho
  omega

end J2.TwoFiftyTwo.DoubleCover

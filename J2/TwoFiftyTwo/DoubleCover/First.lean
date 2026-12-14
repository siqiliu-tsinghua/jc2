module

public import J2.TwoFiftyTwo.DoubleCover.Correct
public import J2.Cover.Orbit

/-! # The first row is divisible by the cubic, including the double root case -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {a b c d t D E J : K} {f g : K[X]}

theorem Head.divide [IsAlgClosed K] (hh : Head P Q f) (hd : f^2 ∣ g^3) : f ∣ g := by
  classical
  by_cases hg : g = 0
  · rw [hg]; exact dvd_zero _
  have hn := hh.monic.ne_zero
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hn
  apply Multiset.le_iff_count.mpr
  intro z
  rw [count_roots,count_roots]
  have hv := (le_rootMultiplicity_iff (pow_ne_zero 3 hg)).mpr
    ((pow_rootMultiplicity_dvd (f^2) z).trans hd)
  rw [order_pow hn,order_pow hg] at hv
  by_cases hz : z = 0
  · rw [hz,hh.simple] at hv ⊢
    omega
  have ht := Cover.two_orders hn hz
  rw [hh.simple,hh.degree] at ht
  omega

/-- The first three equations of the square minus cube. The last one implies
divisibility even when the two nonzero roots of the cubic coincide. -/
structure Jet (P Q : Plane K) (f : K[X]) : Prop where
  one : 2*coeffX Q 1 = 3*f*coeffX P 1
  two : 8*f*coeffX Q 2 = 12*f^2*coeffX P 2+3*coeffX P 1^2
  three : coeffX P 1^3 =
    f^2*(24*f^2*coeffX P 3+12*coeffX P 1*coeffX P 2-16*f*coeffX Q 3)

theorem Head.jet (hh : Head P Q f) (he : x K^4 ∣ Q^2-P^3) : Jet P Q f := by
  have h₁ := coeffX_vanish he (by decide : 1 < 4)
  have h₂ := coeffX_vanish he (by decide : 2 < 4)
  have h₃ := coeffX_vanish he (by decide : 3 < 4)
  simp only [pow_succ Q,pow_succ P,pow_zero,one_mul,coeffX_sub,coeffX_mul,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,Nat.sub_zero,Nat.reduceSub,coeffX_zero,hh.left,hh.right] at h₁ h₂ h₃
  have hn := hh.monic.ne_zero
  have hu : 2*coeffX Q 1 = 3*f*coeffX P 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hn)
    linear_combination h₁
  have hv : 8*f*coeffX Q 2 = 12*f^2*coeffX P 2+3*coeffX P 1^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination 4*h₂ - (2*coeffX Q 1+3*f*coeffX P 1)*hu
  refine ⟨hu,hv,?_⟩
  linear_combination 8*h₃-8*coeffX Q 2*hu-3*coeffX P 1*hv

variable [CharZero K]

theorem UnitPair.first [IsAlgClosed K] (h : UnitPair P Q c d t D E J)
    (hh : Head P Q f) (hj : Jet P Q f) :
    ∃ u v : K, coeffX P 1 = 2*f*(C u*X+C v*X^2) := by
  obtain ⟨g,hg⟩ := hh.divide (g := coeffX P 1) ⟨_,hj.three⟩
  by_cases hn : g = 0
  · exact ⟨0,0,by rw [hg,hn,map_zero];ring⟩
  have hd : (coeffX P 1).natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeffX_coeff]
    exact h.left.off (by omega)
  rw [hg,natDegree_mul hh.monic.ne_zero hn,hh.degree] at hd
  have hz : 2 ≤ (coeffX P 1).natTrailingDegree := by
    have ht := coeff_natTrailingDegree_ne_zero.mpr
      (show coeffX P 1 ≠ 0 by rw [hg]; exact mul_ne_zero hh.monic.ne_zero hn)
    rw [coeffX_coeff,entry] at ht
    have hs := h.low _ (MvPolynomial.mem_support_iff.mpr ht)
    rw [wt_inward,idx_left,idx_right] at hs
    omega
  rw [← row_order_zero,hg,rootMultiplicity_mul (mul_ne_zero hh.monic.ne_zero hn),
    hh.simple,row_order_zero] at hz
  have h₀ : g.coeff 0 = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  refine ⟨g.coeff 1/2,g.coeff 2/2,?_⟩
  have eq (k : K) : 2*C (k/2) = C k := by
    rw [← map_ofNat (C : K →+* K[X]),← map_mul,show 2*(k/2) = k by ring]
  rw [hg]
  conv_lhs => arg 2; rw [g.as_sum_range_C_mul_X_pow' (by omega : g.natDegree < 3)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,
    pow_one,h₀,map_zero]
  linear_combination -f*X*eq (g.coeff 1)-f*X^2*eq (g.coeff 2)

end J2.TwoFiftyTwo.DoubleCover

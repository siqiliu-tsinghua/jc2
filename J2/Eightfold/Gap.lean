module

public import J2.Eightfold.Outer
public import J2.Crossing.PowerColumn
public import J2.Univariate.RootPower

/-! # Closing the gaps between the half and third slopes -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open MvPolynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K} {J : K}
  {w : Weight} {A : ℤ}

theorem gap (hw : 0 < w 1) (hx : 2*w 1 < w 0) (hu : w 0 < 4*w 1) (hn : w 0 ≠ 3*w 1) :
    Gaps 5 (faceCol w A P) := by
  intro i j hi hj hij
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he] at h₁
  rw [wt_pair,ht'] at h₂
  have h₃ : (t 0:ℤ) < d 0 := lt_of_mul_lt_mul_right
    (by have := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hij) hw; omega) (by omega : 0 ≤ w 0)
  have aux (m : ℤ) (hm : m*w 1 < w 0) (hn : w 0 < (m+1)*w 1) : (t 0:ℤ)+1 < d 0 := by
    have h₄ : (i:ℤ)+m < j := lt_of_mul_lt_mul_right (by
      linear_combination h₂.symm + h₁ + hm + mul_le_mul_of_nonneg_right
        (show (t 0:ℤ)+1 ≤ d 0 by omega) (by omega : 0 ≤ w 0)) hw.le
    exact lt_of_mul_lt_mul_right (by
      linear_combination h₁.symm + h₂ + hn + mul_le_mul_of_nonneg_right
        (show (i:ℤ)+(m+1) ≤ j by omega) hw.le) (by omega : 0 ≤ w 0)
  have h₅ : (t 0:ℤ)+1 < d 0 :=
    (lt_or_gt_of_ne hn).elim (fun h => aux 2 hx h) (fun h => aux 3 h hu)
  have h₆ : (i:ℤ)+4 < j := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + 2*hx + mul_le_mul_of_nonneg_right
      (show (t 0:ℤ)+2 ≤ d 0 by omega) (by omega : 0 ≤ w 0)) hw.le
  omega

variable [CharZero K] [IsAlgClosed K]
open Polynomial in
theorem orbit_degree {d n : ℕ} (hd : 0 < d)
    (hf : f ≠ 0) (hs : ∀ i : ℕ, f.coeff i ≠ 0 → d ∣ i)
    (hm : ∀ z : K, n ∣ f.rootMultiplicity z) :
    d*n ∣ f.natDegree-f.rootMultiplicity 0 := by
  let g := contract d f
  have he : f = expand K d g := expand_contract_of_support hd hs
  have hn : g ≠ 0 := fun hz => hf (he.trans (by rw [hz,map_zero]))
  obtain ⟨q,hq,hq'⟩ := order_factor hn 0
  rw [map_zero,sub_zero] at hq
  have hqn : q ≠ 0 := fun hz => hq' (by rw [hz,Polynomial.eval_zero])
  have ho : f.rootMultiplicity 0 = d*g.rootMultiplicity 0 := by
    have hi : (q.comp (Polynomial.X^d)).eval 0 ≠ 0 := by
      rw [eval_comp,eval_X_pow,zero_pow hd.ne']; exact hq'
    have hi' : q.comp (Polynomial.X^d) ≠ 0 := fun hz => hi (by rw [hz,Polynomial.eval_zero])
    rw [he,expand_eq_comp_X_pow]
    conv_lhs => arg 2; arg 1; rw [hq]
    rw [mul_comp,pow_comp,X_comp,← pow_mul,rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) hi'),rootMultiplicity_eq_zero hi,add_zero,
      order_pow X_ne_zero,row_order_zero (f := (Polynomial.X : Polynomial K)),natTrailingDegree_X,mul_one]
  have ht : ∀ z : K, n ∣ q.rootMultiplicity z := by
    intro z
    by_cases hz : z = 0
    · rw [hz,rootMultiplicity_eq_zero hq']; exact dvd_zero _
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq z hd
    have hv' : v ≠ 0 := fun ht => hz (by rw [← hv,ht,zero_pow hd.ne'])
    have hh := hm v
    rw [he,expand_eq_comp_X_pow,order_comp_pow hn hv' hd,hv] at hh
    conv at hh => arg 2; arg 2; rw [hq]
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hqn),
      rootMultiplicity_eq_zero (by rw [IsRoot,eval_X_pow]; exact pow_ne_zero _ hz),zero_add] at hh
    exact hh
  obtain ⟨c,p,hc,hp⟩ := pow_of_orders hqn ht
  have hl := congrArg natDegree hq
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hqn,natDegree_X_pow,hp,natDegree_C_mul hc,
    natDegree_pow] at hl
  rw [ho,he,natDegree_expand,hl]
  refine ⟨p.natDegree,?_⟩
  rw [add_mul,show g.rootMultiplicity 0*d = d*g.rootMultiplicity 0 by ring,
    Nat.add_sub_cancel_left]
  ring

end J2.Eightfold

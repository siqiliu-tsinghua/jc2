module

public import J2.Residue.Regular

/-! # Reading a polynomial residue in both directions -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {m u E F N : ℕ} {a b c r : ℤ}
  {W : Polynomial K} {J : K}

structure Poly (P Q : Plane K) (m : ℕ) (W : Polynomial K) : Prop where
  height : Bound (axis 1) P m
  origin : (slice P m).eval 0 = 1
  data : ∃ (A : Polynomial K) (R : Plane K), A.eval 0 ≠ 0 ∧
    Fraction P Q m A R ∧ slice R (m-1) = A * slice P m * W

theorem Poly.make [CharZero K] [IsAlgClosed K] {U V : Plane K} (hp : Bound (axis 1) P m)
    (hm : 0 < m) (ha : (slice P m).eval 0 = 1) (hd : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m)
    (G : Polynomial K)
    (hU : scaleY (X^u) (subst (x K) (moveY G) P) = x K^E*U)
    (hV : scaleY (X^u) (subst (x K) (moveY G) Q) = x K^F*V)
    (hj : jac U V = MvPolynomial.C J) :
    ∃ W, Poly P Q m W := by
  obtain ⟨d,hq⟩ := bound_exists Q (axis 1)
  obtain ⟨n,R,h⟩ := fraction hp hm hq
  have hA : ((slice P m)^n).eval 0 ≠ 0 := by rw [eval_pow,ha,one_pow]; exact one_ne_zero
  obtain ⟨W,he⟩ := h.regular hp hm (ha ▸ one_ne_zero) hd hA G hU hV hj
  exact ⟨W,hp,ha,_,_,hA,h,he⟩

theorem Poly.move (h : Poly P Q m W) (hm : 0 < m) (G : Polynomial K) :
    Poly (subst (x K) (moveY G) P) (subst (x K) (moveY G) Q) m W := by
  obtain ⟨A,R,hA,hr,he⟩ := h.data
  have hR : Bound (axis 1) R (↑(m-1:ℕ)) := by rw [Nat.cast_sub hm,Nat.cast_one]; exact hr.low
  exact ⟨h.height.subst (bound_x _ _) (bound_moveY _),by rw [h.height.slice_moveY,h.origin],
    A,_,hA,hr.move G,by rw [hR.slice_moveY,h.height.slice_moveY,he]⟩

theorem Poly.jet (h : Poly P Q m W) (hm : 0 < m) (hN : 0 < N) :
    ∃ B R, Piece P Q B R m N ∧ border B = border P ∧
      ∀ i < N, entry R i (m-1) = W.coeff i := by
  obtain ⟨A,R,hA,hr,he⟩ := h.data
  obtain ⟨d,hq⟩ := bound_exists Q (axis 1)
  obtain ⟨B,U,hb,hp,hu⟩ := hr.jet h.height hm (by rw [h.origin]; exact one_ne_zero) hq hN
  rw [h.origin,map_one,one_mul] at hp
  rw [he,← mul_sub] at hu
  have hc := coprime_linear (show (A*slice P m).eval 0 ≠ 0 by rw [eval_mul,h.origin,mul_one]; exact hA)
  rw [map_zero,sub_zero] at hc
  refine ⟨B,U,hb,hp.symm,fun i hi => ?_⟩
  have ht := X_pow_dvd_iff.mp (hc.pow_left.dvd_of_dvd_mul_left hu) i hi
  rw [coeff_sub,slice_coeff,sub_eq_zero] at ht
  exact ht.symm

theorem Poly.nonzero (h : Poly P Q m W) : slice P m ≠ 0 := by
  intro he
  have := h.origin
  rw [he,eval_zero] at this
  exact zero_ne_one this

theorem Poly.direction [CharZero K] [IsAlgClosed K] (h : Poly P Q m W) (hm : 0 < m)
    (hw : Bound (dir a b) P r) (ha : 0 < a)
    (he : ((slice P m).natDegree:ℤ)*a+m*b = r) (hn : W ≠ 0)
    (hj : Source P Q E F c) (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*E)
    (hg : (b-a*c)*m ≤ r-a*E) :
    ∃ (z : K) (k : ℕ), 0 < k ∧ k ≤ m ∧ (faceCol (dir a b) r P).rootMultiplicity z = k ∧
      r-a*E ≤ (b+a*(F-(E:ℤ)-W.natDegree))*k := by
  obtain ⟨A,R,hA,hr,hR⟩ := h.data
  have h₀ : A ≠ 0 := fun he => hA (by rw [he,eval_zero])
  have h₁ : slice R (m-1) ≠ 0 := by rw [hR]; exact mul_ne_zero (mul_ne_zero h₀ h.nonzero) hn
  have h₂ : Bound (dir a b) (along A) (A.natDegree*a) := by
    intro d hd
    have ht := along_bound _ _ hd
    rw [wt_axis] at ht
    have hc : (slice (along A) (d 1)).coeff (d 0) ≠ 0 := by
      rw [slice_coeff,entry,idx_eta]
      exact MvPolynomial.mem_support_iff.mp hd
    rw [slice_along,ite_eq_left (by omega)] at hc
    rw [wt_dir,show d 1 = 0 by omega,Nat.cast_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_natDegree_of_ne_zero hc) ha.le
  obtain ⟨z,k,hk,hle,hz,ht⟩ := hr.direction h.height hm hw ha.ne' he
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h.nonzero) h₂
    (i := (slice R (m-1)).natDegree) (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h₁)
    hj hc hE hg
  rw [hR,natDegree_mul (mul_ne_zero h₀ h.nonzero) hn,natDegree_mul h₀ h.nonzero,
    Nat.cast_add,Nat.cast_add] at ht
  refine ⟨z,k,hk,hle,hz,?_⟩
  convert ht using 2
  linear_combination he

end J2.Residue

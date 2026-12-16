module

public import J2.SevenEight.Growth

/-! # Reading the regularity conditions in the polynomial table -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open MvPolynomial Residue IntegralAxis TwoRoots Cover

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}
    {A B : RatPlane K} {L : ℤ} {W : Plane K}

theorem lift_at (hp : Bound (dir 4 (-1)) P L) (ha : A ≠ 0) (B : RatPlane K) :
    atPair (base K) A (A^4*B) (reindex (dir 4 (-1)) L 0 P) =
      A^L * atPair (base K) B A P := by
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have he : A^(L-wt (dir 4 (-1)) m).toNat*(A^4)^(m 0) = A^L*A^(m 1) := by
    rw [← pow_mul,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (hp m hm)),
      ← zpow_natCast _ (4*m 0),← zpow_natCast _ (m 1),← zpow_add₀ ha,← zpow_add₀ ha]
    congr 1
    rw [wt_dir]; push_cast; ring
  rw [reindex_term,monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,
    map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,mul_pow,← mul_assoc (A^_),he]
  ring

theorem unit_at (R : Polynomial K) (W : Plane K) :
    OnAxis (X₀ K^3*((X₀ K)⁻¹^3-embed K (plug W R))) 1 := by
  have ht := (OnAxis.xzero (K := K) |>.pow 3).mul (OnAxis.poly (plug W R))
  rw [mul_sub,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (sx_ne K))]
  simpa using OnAxis.one.sub ht

theorem unit_power (ha : OnAxis A 1) (L : ℤ) : OnAxis (A^L) 1 := by
  cases L with
  | ofNat n => simpa using ha.pow n
  | negSucc n =>
    have hh := OnAxis.inv (a := (1:K)) (by rw [map_one]; exact ha) one_ne_zero
    simpa [zpow_negSucc] using hh.pow (n+1)

variable [CharZero K]

theorem regular_at (hw : pderiv 1 W = x K^9) (hp : Bound (dir 4 (-1)) P L)
    (hu : Width 3 W R P (9*i)) (hl : L = n-3*(i:ℤ)) :
    RegularAt ((X₀ K)⁻¹^3-embed K (plug W R))
      (((X₀ K)⁻¹^3-embed K (plug W R))^4*embed K W) n (reindex (dir 4 (-1)) L 0 P) := by
  induction n generalizing P i L with
  | zero => trivial
  | succ n ih =>
    rw [RegularAt]
    constructor
    · let A := (X₀ K)⁻¹^3-embed K (plug W R)
      have ha := unit_at R W
      have hn : A ≠ 0 := (mul_ne_zero_iff.mp (ha.ne one_ne_zero)).2
      obtain ⟨U,hU⟩ := hu
      have hv := (unit_power ha L).mul (OnAxis.poly U)
      rw [lift_at hp hn]
      refine ⟨1*border U,?_⟩
      rw [hU,mul_zpow,← zpow_natCast _ 3,← zpow_mul,mul_mul_mul_comm,
        ← zpow_natCast _ (9*i),← zpow_add₀ (sx_ne K),
        show (↑(3:ℕ):ℤ)*L+↑(9*i:ℕ) = ↑(3*(n+1):ℕ) by omega,zpow_natCast] at hv
      exact hv
    rw [reindex_partial]
    apply ih (hp.partial 0) (i := i+1)
    · rw [Nat.mul_succ]
      exact hu.deriv (by decide) hw
    rw [dir_zero]; omega

def bend (u v w : K) : Polynomial K :=
  Polynomial.C u*Polynomial.X^2+Polynomial.C v*Polynomial.X^3+Polynomial.C w*Polynomial.X^4

omit [CharZero K] in
theorem small_shift (hf : f.natDegree ≤ 4) (hp : Bound ordinary (subst (x K) (moveY f) P) n) :
    ∃ u v w : K, Bound ordinary (subst (x K) (moveY (bend u v w)) P) n := by
  let g := bend (f.coeff 2) (f.coeff 3) (f.coeff 4)
  have hh : (f-g).natDegree ≤ 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ 4 < i by omega) with rfl|rfl|rfl|hb
    all_goals simp only [g,bend,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_sub,
      Polynomial.coeff_add]
    all_goals norm_num
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt hb)]
    split_ifs <;> first | omega | simp
  have hv := along_degree hh 1
  rw [show dir 1 1 = ordinary by funext i; simp [dir,ordinary]] at hv
  have ht := hp.subst (bound_x K _) ((bound_y K _).add hv)
  rw [moveY,subst_subst,subst_x,map_sub,subst_y,subst_along,map_sub,
    show y K+(along f-along g)-along f = moveY g by unfold moveY; ring] at ht
  exact ⟨_,_,_,ht⟩

theorem Folded.degree (h : Folded P 7) (ht : Table (C a*lift4 7 P) 7) :
    ∃ u v w : K, Bound ordinary (subst (x K) (moveY (bend u v w)) (C a*lift4 7 P)) 7 := by
  let H := C a*lift4 7 P
  let f := Polynomial.C (7:K)⁻¹*slice H 6
  have hl : f.natDegree ≤ 4 :=
    Polynomial.natDegree_C_mul_le _ _ |>.trans (ht.high.slice_degree (by decide))
  apply small_shift hl
  have hu := ht.monic.bound
  have hs : slice (subst (x K) (moveY f) H) (6+1) = Polynomial.C 1 := by
    rw [hu.slice_moveY,ht.monic.top,map_one]
  have hz : slice (subst (x K) (moveY f) H) 6 = 0 := by
    rw [hu.slice_moveY_next ht.monic.top]
    change slice H 6-(↑(6:ℕ)+1:Polynomial K)*f = 0
    rw [show (↑(6:ℕ)+1:Polynomial K) = Polynomial.C 7 by norm_num [map_ofNat]]
    unfold f
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (by norm_num),map_one,one_mul,sub_self]
  obtain ⟨R,W,hw,hr⟩ := h.regular
  have hb := ((regular_at hw h.tilt (i := 0) (n := 7) hr (by decide)).scale a).move f
  exact (centered (unit_at R W) hb (hu.subst (bound_x K _) (bound_moveY f))
    hs one_ne_zero hz).2

end J2.SevenEight

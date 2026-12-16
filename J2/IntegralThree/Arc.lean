module

public import J2.IntegralAxis.Fold

/-! # The polynomial part of an arbitrary integral terminal arc -/

@[expose] public section
noncomputable section
namespace J2.IntegralThree
open IntegralAxis TwoRoots MvPolynomial Residue

variable {K : Type*} [Field K] {p n : ℕ} {A f : Polynomial K} {a : K}

def arc (p : ℕ) (A : Polynomial K) := x K^p*y K+along A

theorem arc_border (hp : 0 < p) (A : Polynomial K) :
    border (arc p A) = Polynomial.C (A.eval 0) := by
  simp [arc,hp.ne',border_along]

theorem expand_arc (hp : 0 < p) (A : Polynomial K) (n : ℕ) :
    ∃ L : Plane K, arc p A^(n+1) = along A^(n+1)+x K^p*L ∧
      border L = Polynomial.C (((n:K)+1)*A.eval 0^n)*Polynomial.X := by
  induction n with
  | zero => exact ⟨y K,by simp [arc,add_comm],by simp⟩
  | succ n ih =>
    obtain ⟨L,he,hb⟩ := ih
    refine ⟨arc p A*L+y K*along A^(n+1),?_,?_⟩
    · rw [pow_succ' _ (n+1),he,pow_succ' (along A) (n+1)]
      unfold arc
      ring
    simp only [map_add,map_mul,map_pow,arc_border hp,hb,border_y,border_along,
      Nat.cast_succ,map_one]
    ring

def valueAt (p : ℕ) (A : Polynomial K) (w : RatPlane K) :=
  atPair (base K) ((X₀ K)⁻¹*embed K (arc p A)) w

/-- The polynomial part of f(x)/x^n in the coordinate W/x.
At n < p the error is zero on the entire border, including its y term. -/
theorem part (hp : n < p) (ha : A.eval 0 ≠ 0) (f : Polynomial K) :
    ∃ (R : Polynomial K) (V : Plane K), R.natDegree ≤ n ∧ border V = 0 ∧
      ∀ w, embed K V + valueAt p A w (along R) = (X₀ K)⁻¹^n * embed K (along f) := by
  induction n generalizing f with
  | zero =>
    refine ⟨Polynomial.C (f.eval 0),along f-C (f.eval 0),by simp,
      by rw [map_sub,border_along,border_C,sub_self],fun w => ?_⟩
    rw [valueAt,along_C,at_C,map_sub,pow_zero,one_mul]
    exact sub_add_cancel ..
  | succ n ih =>
    let c := f.eval 0 / A.eval 0^(n+1)
    have hc : Polynomial.X ∣ f-Polynomial.C c * A^(n+1) := by
      rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_sub,
        Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,div_mul_cancel₀ _ (pow_ne_zero _ ha),sub_self]
    obtain ⟨F,hF⟩ := hc
    obtain ⟨R,V,hr,hv,he⟩ := ih (by omega) F
    obtain ⟨L,hl,hb⟩ := expand_arc (by omega : 0 < p) A n
    refine ⟨Polynomial.C c*Polynomial.X^(n+1)+R,V-C c*(x K^(p-(n+1))*L),?_,?_,fun w => ?_⟩
    · exact (Polynomial.natDegree_add_le ..).trans (max_le
        ((Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_pow _).le) (by omega))
    · simp [hv,show p-(n+1) ≠ 0 by omega]
    have hh : along f = C c*along A^(n+1)+x K*along F := by
      rw [sub_eq_iff_eq_add.mp hF,map_add,map_mul,along_X,map_mul,along_C,map_pow,add_comm]
    rw [map_sub,map_add along,map_add (valueAt p A w),eq_sub_iff_add_eq.mpr (he w),hh]
    have hx := sx_ne K
    have hz : embed K (arc p A)^(n+1) =
        embed K (along A)^(n+1)+embed K (x K)^(n+1)*embed K (x K^(p-(n+1))*L) := by
      rw [← map_pow,hl,map_add,map_pow,← map_pow (embed K) (x K),← map_mul,
        ← mul_assoc,← pow_add,Nat.add_sub_of_le hp.le]
    simp only [valueAt,X₀,map_add,map_mul,map_pow,at_C,at_x,mul_pow,along_C,along_X,
      show ∀ v : K, base K v = embed K (C v) from fun _ => rfl]
    rw [hz]
    simp only [map_mul,map_pow]
    simp only [inv_pow]
    field_simp
    ring

/-- A degree-p polynomial extracting the full polar part. Its error is
linear on the border with nonzero slope. -/
theorem bend [CharZero K] (hp : 0 < p) (ha : A.eval 0 ≠ 0) :
    ∃ (R : Polynomial K) (V : Plane K) (b : K), R.natDegree = p ∧ b ≠ 0 ∧
      border V = Polynomial.C b*Polynomial.X ∧
      embed K V + valueAt p A (embed K V) (along R) = (X₀ K)⁻¹^p := by
  obtain _|n := p
  · omega
  let c := (A.eval 0^(n+1))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
  have hd : Polynomial.X ∣ 1-Polynomial.C c * A^(n+1) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_sub,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_one,
      inv_mul_cancel₀ (pow_ne_zero _ ha),sub_self]
  obtain ⟨F,hF⟩ := hd
  obtain ⟨R,V,hr,hv,he⟩ := part (Nat.lt_succ_self n) ha F
  obtain ⟨L,hl,hb⟩ := expand_arc hp A n
  refine ⟨Polynomial.C c*Polynomial.X^(n+1)+R,V-C c*L,
    -(c*(((n:K)+1)*A.eval 0^n)),?_,?_,?_,?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,
      Polynomial.natDegree_C_mul hc,Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_C_mul hc,Polynomial.natDegree_X_pow]
    omega
  · exact neg_ne_zero.mpr (mul_ne_zero hc (mul_ne_zero (by exact_mod_cast n.succ_ne_zero)
      (pow_ne_zero _ ha)))
  · simp only [map_sub,hv,map_mul,border_C,hb,map_neg,zero_sub,neg_mul,mul_assoc]
  have hh : 1 = C c*along A^(n+1)+x K*along F := by
    have ht := congrArg along (sub_eq_iff_eq_add.mp hF)
    rw [map_one,map_add,map_mul,along_X,map_mul,along_C,map_pow,add_comm] at ht
    exact ht
  let w := embed K (V-C c*L)
  change embed K (V-C c*L)+valueAt (n+1) A w _ = _
  rw [map_sub,map_add along,map_add (valueAt _ _ _),eq_sub_iff_add_eq.mpr (he w)]
  have hx := sx_ne K
  have hz : embed K (arc (n+1) A)^(n+1) =
      embed K (along A)^(n+1)+embed K (x K)^(n+1)*embed K L := by
    rw [← map_pow,hl,map_add,map_pow,map_mul,map_pow]
  have he' := congrArg (embed K) hh
  simp only [map_one,map_add,map_mul,map_pow] at he'
  simp only [valueAt,X₀,map_mul,map_pow,at_C,at_x,mul_pow,along_C,along_X,
    show ∀ v : K, base K v = embed K (C v) from fun _ => rfl]
  rw [hz]
  simp only [inv_pow]
  field_simp
  linear_combination -(embed K (x K)^n)*he'

end J2.IntegralThree

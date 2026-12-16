module

public import J2.SevenEight.Grid

/-! # Recovering total degree from regular vertical derivatives -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open MvPolynomial Residue IntegralAxis TwoRoots Cover

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}
    {A B : RatPlane K}

/-- A value with a pole of order at most 3d on the old axis. -/
def Limited (A : RatPlane K) (d : ℕ) : Prop :=
  ∃ f, OnAxis (X₀ K^(3*d)*A) f

theorem Limited.sub (ha : Limited A n) (hb : Limited B n) : Limited (A-B) n := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨u-v,by rw [mul_sub]; exact hu.sub hv⟩

theorem Limited.scale (ha : Limited A n) (k : K) : Limited (base K k*A) n := by
  obtain ⟨u,hu⟩ := ha
  exact ⟨_,by rw [mul_left_comm]; exact (OnAxis.coeff k).mul hu⟩

theorem coarse (hp : Bound ordinary P n) (ha : OnAxis (X₀ K^3*A) 1) (hb : Limited B 1) :
    Limited (atPair (base K) A B P) n := by
  obtain ⟨v,hv⟩ := hb
  have hp' : Bound (dir 3 3) P ↑(3*n:ℕ) := by
    intro m hm
    have := hp m hm
    rw [wt_ordinary,degree_pair] at this
    rw [wt_dir]; omega
  have hu := OnAxis.probe hp' (U := 1) (V := vertical v) (by rwa [map_one])
    (by rw [border_vertical]; exact hv)
  rw [readRat,dir_zero,dir_one,← mul_assoc,← mul_assoc _ (X₀ K^3),
    show (-3:ℤ) = -↑(3:ℕ) by rfl,zpow_neg,zpow_natCast,zpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ (sx_ne K)),one_mul,one_mul] at hu
  exact ⟨_,hu⟩

theorem along_growth (ha : OnAxis (X₀ K^3*A) 1)
    (hf : Limited (atPair (base K) A B (along f)) n) : f.natDegree ≤ n := by
  by_cases hz : f = 0
  · simp [hz]
  obtain ⟨u,hu⟩ := hf
  have hv : OnAxis (embed K (y K)) (Polynomial.C 1*Polynomial.X) := by
    simpa using OnAxis.poly (y K)
  have he : readRat (dir 3 0) (along f) (X₀ K^3*A) (embed K (y K)) =
      atPair (base K) A B (along f) := by
    rw [readRat,dir_zero,← mul_assoc,show (-3:ℤ) = -↑(3:ℕ) by rfl,zpow_neg,zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ (sx_ne K)),one_mul]
    clear hu hz
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [← he,← zpow_natCast] at hu
  have hl := OnAxis.bound (w := dir 3 0) (by decide) one_ne_zero one_ne_zero
    (by rw [map_one]; exact ha) hv hu
  have hc : entry (along f) f.natDegree 0 ≠ 0 := by
    rw [← slice_coeff,slice_along,ite_eq_left rfl,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hz
  have hx := hl _ (mem_support_iff.mpr hc)
  rw [wt_dir,idx_left,idx_right] at hx
  omega

variable [CharZero K]

theorem degree_step (hp : Bound ordinary (pderiv 1 P) n)
    (ha : OnAxis (X₀ K^3*A) 1) (hb : Limited B 1)
    (he : Limited (atPair (base K) A B P) (n+1)) : Bound ordinary P ↑(n+1:ℕ) := by
  have ht : Bound ordinary (P-along (slice P 0)) ↑(n+1:ℕ) := by
    intro d hd
    have hu : entry (P-along (slice P 0)) (d 0) (d 1) ≠ 0 := by
      rw [entry,idx_eta]; exact mem_support_iff.mp hd
    rw [← slice_coeff,slice_sub,slice_along] at hu
    rw [wt_ordinary,degree_pair]
    generalize d 1 = j at hu ⊢
    cases j with
    | zero => simp at hu
    | succ j =>
      simp only [Ne.symm (Nat.succ_ne_zero j),ite_false,sub_zero,
        slice_coeff] at hu
      have hv : entry (pderiv 1 P) (d 0) j ≠ 0 := by
        rw [entry_dy]; exact mul_ne_zero hu (by exact_mod_cast (Nat.succ_pos j).ne')
      have := hp _ (mem_support_iff.mpr hv)
      rw [wt_ordinary,degree_pair,idx_left,idx_right] at this
      omega
  have hu := he.sub (coarse ht ha hb)
  rw [map_sub,sub_sub_cancel] at hu
  have hv := along_degree (along_growth ha hu) 1
  rw [show dir 1 1 = ordinary by funext i; simp [dir,ordinary]] at hv
  simpa only [sub_add_cancel] using ht.add hv

/-- Bounds on the derivatives of positive residual degree. -/
def RegularAt (A B : RatPlane K) : ℕ → Plane K → Prop
  | 0, _ => True
  | d+1, P => Limited (atPair (base K) A B P) (d+1) ∧ RegularAt A B d (pderiv 1 P)

theorem centered (ha : OnAxis (X₀ K^3*A) 1)
    (hr : RegularAt A B (n+1) P) (hp : Bound (axis 1) P ↑(n+1:ℕ))
    (hc : slice P (n+1) = Polynomial.C a) (hn : a ≠ 0)
    (hz : slice P n = 0) :
    Limited B 1 ∧ Bound ordinary P ↑(n+1:ℕ) := by
  induction n generalizing P a with
  | zero =>
    have he : P = C a*y K := by
      apply slice_ext
      intro i
      rw [slice_scale,show slice (y K) i = if 1 = i then 1 else 0 by
        simpa using slice_y_pow (K := K) 1 i]
      rcases (show i = 0 ∨ i = 1 ∨ 1 < i by omega) with rfl|rfl|hi
      · simp [hz]
      · simpa using hc
      rw [hp.slice_zero (by omega),ite_eq_right (by omega),mul_zero]
    rw [RegularAt,he] at hr
    have hu := hr.1.scale a⁻¹
    rw [map_mul,at_C,at_y,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at hu
    rw [he]
    exact ⟨hu,(bound_y _ _).C_mul a⟩
  | succ n ih =>
    rw [RegularAt] at hr
    have ht : Bound (axis 1) (pderiv 1 P) ↑(n+1:ℕ) := by
      simpa using hp.partial 1
    have hu : slice (pderiv 1 P) (n+1) = Polynomial.C (↑(n+2:ℕ)*a) := by
      rw [slice_dy,hc,map_mul,map_natCast]; push_cast; ring
    have hv : slice (pderiv 1 P) n = 0 := by rw [slice_dy,hz,mul_zero]
    obtain ⟨hb,hd⟩ := ih hr.2 ht hu (mul_ne_zero (by exact_mod_cast (Nat.succ_pos (n+1)).ne') hn) hv
    exact ⟨hb,degree_step hd ha hb hr.1⟩

omit [CharZero K] in
theorem RegularAt.scale (h : RegularAt A B n P) (c : K) : RegularAt A B n (C c*P) := by
  induction n generalizing P with
  | zero => trivial
  | succ n ih =>
    rw [RegularAt] at h ⊢
    simp only [map_mul,at_C,Derivation.leibniz,pderiv_C,smul_eq_mul,mul_zero,add_zero]
    exact ⟨h.1.scale c,ih h.2⟩

omit [CharZero K] in
theorem RegularAt.move (h : RegularAt A B n P) (f : Polynomial K) :
    RegularAt A (B+atPair (base K) A 0 (along f)) n (subst (x K) (moveY f) P) := by
  induction n generalizing P with
  | zero => trivial
  | succ n ih =>
    have he (z : RatPlane K) : atPair (base K) A z (along f) = atPair (base K) A 0 (along f) := by
      clear h ih
      induction f using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
      | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [RegularAt] at h ⊢
    constructor
    · rw [at_subst,at_x,moveY,map_sub,at_y,he (B+_),add_sub_cancel_right]
      exact h.1
    simpa [pderiv_subst,x,moveY,y,along_dy] using ih h.2

end J2.SevenEight

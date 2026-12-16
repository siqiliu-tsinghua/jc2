module

public import J2.FourClusters.Descent

/-! # Evaluation is stable under a seventh-order change of centre -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)
open MvPolynomial (pderiv)

theorem atCurve_zero (P : Plane K) : atCurve 0 P = slice P 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [atCurve_C,← along_C,slice_along,ite_eq_left rfl]
  | add p q hp hq => rw [map_add,slice_add,hp,hq]
  | mul_X p i ih =>
    rw [map_mul,slice_mul,Finset.sum_range_one,ih]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · rw [show MvPolynomial.X 0 = x K from rfl,atCurve_x]
      rw [← pow_one (x K),slice_x_pow]; simp
    rw [show MvPolynomial.X 1 = y K from rfl,atCurve_y]
    rw [← pow_one (y K),slice_y_pow]; simp

theorem congr_curve (h : Agree N f g) (P : Plane K) : Agree N (atCurve f P) (atCurve g P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [atCurve_C]; exact .refl _
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | mul_X p i ih =>
    rw [map_mul,map_mul]
    apply ih.mul
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change Agree N (atCurve f (x K)) (atCurve g (x K))
      rw [atCurve_x,atCurve_x]
      exact .refl _
    change Agree N (atCurve f (y K)) (atCurve g (y K))
    rwa [atCurve_y,atCurve_y]

theorem perturb (hf : Agree 7 g f) :
    ∃ L : K[X], Agree 9 L 0 ∧ ∀ P, expand K 4 (atCurve g P) = atCurve L (scope f P) := by
  obtain ⟨M,hm⟩ := hf
  refine ⟨X^9*expand K 4 M,by unfold Agree; rw [sub_zero]; exact dvd_mul_right _ _,?_⟩
  intro P
  induction P using MvPolynomial.induction_on with
  | C c => simp [scope]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i ih =>
    rw [map_mul,map_mul,map_mul,map_mul,ih]
    congr 1
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · rw [show MvPolynomial.X 0 = x K from rfl]
      simp [scope]
    rw [show MvPolynomial.X 1 = y K from rfl,atCurve_y,sub_eq_iff_eq_add.mp hm]
    simp [scope]
    ring

theorem close_sample (hf : Agree 7 g f) (hp : scope f P = x K^m*A) :
    Agree (m+9) (expand K 4 (atCurve g P)) (X^m*slice A 0) := by
  obtain ⟨L,hL,he⟩ := perturb hf
  rw [he,hp,map_mul,map_pow,atCurve_x,← atCurve_zero]
  unfold Agree
  rw [← mul_sub,pow_add]
  exact mul_dvd_mul (dvd_refl _) (congr_curve hL A)

theorem sample (hf : Agree 7 g f) (hp : scope f P = x K^(4*m)*A) :
    Agree (m+3) (atCurve g P) (X^m*down A 0) := by
  apply GD.Agree.of_coeff
  intro i hi
  have he := (close_sample hf hp).coeff (by omega : 4*i < 4*m+9)
  rw [coeff_expand_mul' (by decide : 0 < 4)] at he
  rw [he]
  by_cases hl : i < m
  · rw [X_pow_dvd_iff.mp (dvd_mul_right (X^(4*m)) (slice A 0)) _ (by omega),
      X_pow_dvd_iff.mp (dvd_mul_right (X^m) (down A 0)) i hl]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
  rw [mul_add,mul_comm 4 m,add_comm,coeff_X_pow_mul,add_comm m,coeff_X_pow_mul,
    down_coeff,slice_coeff]

theorem sample48 (hf : Agree 7 g f) (hp : scope f P = x K^183*A) (ha : Quiet A 6) :
    X^48 ∣ atCurve g P := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have he := (close_sample hf hp).coeff (by omega : 4*i < 183+9)
  rw [coeff_expand_mul' (by decide : 0 < 4)] at he
  rw [he]
  by_cases hl : 4*i < 183
  · exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ hl
  obtain ⟨j,hj⟩ : ∃ j, 4*i = j+183 := ⟨4*i-183,by omega⟩
  rw [hj,coeff_X_pow_mul,slice_coeff,← coeffX_coeff,ha j (by omega) (by omega) (by omega),coeff_zero]

theorem sample41 (hf : Agree 7 g f) (hp : scope f P = x K^183*A) :
    Agree 44 (atCurve g (pderiv 1 P)) (X^41*down A 1) := by
  have hd : scope f (pderiv 1 P) = x K^(4*41)*pderiv 1 A := by
    apply mul_left_cancel₀ (pow_ne_zero 19 (MvPolynomial.X_ne_zero 0 : x K ≠ 0))
    have he := congrArg (pderiv 1) hp
    simp [scope,pderiv_subst,along_dy,x,y] at he
    rw [← mul_assoc,← pow_add,mul_comm (x K^19)]
    exact he
  have h := sample hf hd
  simp [down,slice_dy] at h ⊢
  exact h

end J2.FourClusters

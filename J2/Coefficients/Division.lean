module

public import J2.Coefficients.Leading
public import J2.Local.Slide

/-! # Division and approximate square roots with a monic vertical row -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {S P R : Plane K} {a : ℤ} {m n γ : ℕ}

theorem along_term_bound (p : Polynomial K) (n : ℕ) :
    Bound (axis 1) (along p*y K^n) n :=
  ((along_bound p).mul (bound_y_pow _ _)).mono (by omega)

theorem MonicY.cancel (hs : MonicY S m) (hr : Bound (axis 1) R a)
    (ha : (m:ℤ) ≤ a) :
    Bound (axis 1) (R-S*(along (slice R a.toNat)*y K^(a-m).toNat)) (a-1) := by
  have h := along_term_bound (slice R a.toNat) (a-m).toNat
  have he := hs.bound.slice_mul h
  have hd : m+(a-m).toNat = a.toNat := by omega
  rw [hd,hs.top,slice_along_term,ite_eq_left rfl,one_mul] at he
  have hb := hr.sub ((hs.bound.mul h).mono (by omega))
  have ht : Bound (axis 1) (R-S*(along (slice R a.toNat)*y K^(a-m).toNat)) (↑a.toNat:ℤ) :=
    hb.mono (by omega)
  exact (ht.drop_slice (by rw [slice_sub,he,sub_self])).mono (by omega)

theorem MonicY.divide (hs : MonicY S m) (hm : 0 < m) (hr : Bound (axis 1) R a) :
    ∃ L : Plane K, Bound (axis 1) L (a-m) ∧ Bound (axis 1) (R-S*L) ((m:ℤ)-1) := by
  induction hn : a.toNat using Nat.strong_induction_on generalizing a R with
  | h n ih =>
    by_cases ha : (m:ℤ) ≤ a
    · let W := along (slice R a.toNat)*y K^(a-m).toNat
      obtain ⟨L,hl,he⟩ := ih _ (by omega) (hs.cancel hr ha) rfl
      refine ⟨W+L,((along_term_bound _ _).mono (by omega)).add (hl.mono (by omega)),?_⟩
      rw [mul_add,← sub_sub]
      exact he
    · exact ⟨0,bound_zero _ _,by rw [mul_zero,sub_zero]; exact hr.mono (by omega)⟩

theorem Bound.square_level (h : Level (dir 1 γ) P m) :
    Level (dir 1 γ) (P^2) (2*m) :=
  (h.pow _).mono (by push_cast; exact le_of_eq (by ring))

theorem Bound.term_level (h : Level (dir 1 γ) R (2*m)) (ha : (m:ℤ) ≤ a)
    (hl : a ≤ 2*(m:ℤ)) :
    Level (dir 1 γ) (along (slice R a.toNat)*y K^(a-m).toNat) m := by
  have hd := h.slice_degree (j := a.toNat) (n := (2*(m:ℤ)-a).toNat*γ) (by
    rw [dir_one,Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ 2*(m:ℤ)-a),
      Int.toNat_of_nonneg (by omega : 0 ≤ a)]
    push_cast
    exact le_of_eq (by ring))
  apply ((along_degree hd γ).mul ((bound_y _ _).pow _)).mono
  rw [dir_one,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ 2*(m:ℤ)-a),
    Int.toNat_of_nonneg (by omega : 0 ≤ a-m)]
  exact le_of_eq (by ring)

variable [CharZero K]

theorem MonicY.approximate (h : MonicY S m) (hs : Level (dir 1 γ) S m)
    (hp : Level (dir 1 γ) P (2*m)) (hm : 0 < m)
    (hn : slice S (m-1) = 0)
    (hr : Bound (axis 1) (P-S^2) a) (ha : a ≤ 2*(m:ℤ)-2) :
    ∃ U : Plane K, MonicY U m ∧ Level (dir 1 γ) U m ∧ slice U (m-1) = 0 ∧
      Bound (axis 1) (P-U^2) ((m:ℤ)-1) := by
  induction hl : a.toNat using Nat.strong_induction_on generalizing a S with
  | h l ih =>
    by_cases hb : (m:ℤ) ≤ a
    · let W := along (slice (P-S^2) a.toNat)*y K^(a-m).toNat
      let c := (2:K)⁻¹
      let U := S+C c*W
      have hw := (along_term_bound (slice (P-S^2) a.toNat) (a-m).toNat).C_mul c
      have hu : MonicY U m := h.add hw (by omega)
      have hv : Level (dir 1 γ) U m :=
        hs.add (((hp.sub hs.square_level).term_level hb (by omega)).C_mul _)
      have ht : slice U (m-1) = 0 := by
        rw [show U = _ from rfl,slice_add,hn,hw.slice_zero (by omega),add_zero]
      have hx : (2:Plane K)*C c = 1 := by
        rw [← map_ofNat (C : K →+* Plane K),← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
      have he : P-U^2 = P-S^2-S*W-(C c*W)^2 := by
        unfold U
        linear_combination -S*W*hx
      have hr' : Bound (axis 1) (P-U^2) (a-1) := by
        rw [he]
        exact (h.cancel hr hb).sub ((hw.pow 2).mono (by omega))
      exact ih _ (by omega) hu hv ht hr' (by omega) rfl
    · exact ⟨S,h,hs,hn,hr.mono (by omega)⟩

theorem MonicY.square_root (h : MonicY P (2*m))
    (hp : Level (dir 1 γ) P (2*m)) (hm : 0 < m) (hn : slice P (2*m-1) = 0) :
    ∃ S : Plane K, MonicY S m ∧ Level (dir 1 γ) S m ∧ slice S (m-1) = 0 ∧
      Bound (axis 1) (P-S^2) ((m:ℤ)-1) := by
  have hy : MonicY (y K^m) m := ⟨bound_y_pow _ _,by rw [slice_y_pow,ite_eq_left rfl]⟩
  have ht := h.sub (hy.pow 2)
  rw [← Nat.cast_one (R := ℤ),← Nat.cast_sub (by omega : 1 ≤ 2*m)] at ht
  have hr := ht.drop_slice (by
    rw [slice_sub,hn,← pow_mul,mul_comm m 2,slice_y_pow,ite_eq_right (by omega),sub_zero])
  exact hy.approximate ((bound_y _ _).pow m) hp hm
    (by rw [slice_y_pow,ite_eq_right (by omega)]) hr (by omega)

open Polynomial in
theorem MonicY.border_sqrt {f : Polynomial K} (hs : MonicY S m) (hd : f.natDegree = m)
    (hf : f.Monic) (hm : 0 < m)
    (hb : border P = f^2) (hr : Bound (axis 1) (P-S^2) ((m:ℤ)-1)) : border S = f := by
  have h₁ : (border S).coeff m = 1 := by rw [← slice_border,hs.top,eval_one]
  have h₂ : (border S+f).coeff m ≠ 0 := by
    rw [coeff_add,h₁,← hd,hf.coeff_natDegree]
    norm_num
  have h₃ : (f^2-(border S)^2).natDegree ≤ m-1 := by
    rw [← hb,← map_pow,← map_sub]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    rw [← slice_border,hr.slice_zero (by omega),Polynomial.eval_zero]
  by_contra he
  have h₄ : border S+f ≠ 0 := fun hz => h₂ (by rw [hz,coeff_zero])
  rw [sq_sub_sq,mul_comm,add_comm f,natDegree_mul (sub_ne_zero.mpr (Ne.symm he)) h₄] at h₃
  have := le_natDegree_of_ne_zero h₂
  omega

end J2

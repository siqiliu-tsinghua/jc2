module

public import J2.TwoFiftyFive.Nine.Origin
public import J2.Moment.FourDegree

/-! # The moment source at the opposite end of the exchanged coordinate -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)
variable {W : Plane K} {B : K}

theorem cross_box (h : Moment.Box P m n) : Moment.Box (cross n P) n m := by
  refine ⟨?_,h.left.cross_bound n⟩
  intro d hd
  obtain ⟨u,_,rfl⟩ := reindex_hit hd
  rw [wt_axis,idx_left,wt_axis]; omega

theorem turn_cross (h : Moment.Box P m n) :
    Moment.turn n m (cross n P) = reindex (axis 0) m 1 P := by
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := h.right _ hd
  rw [wt_axis] at hh
  rw [TwoTen.Ten.cross,reindex_monomial,Moment.turn_monomial,
    reindex_monomial,wt_axis,wt_axis,idx_left,idx_right]
  congr 3 <;> omega

theorem vertical_axis (D : Polynomial K) : Bound (axis 0) (vertical D) 0 := by
  intro m hm
  have hv : entry (vertical D) (m 0) (m 1) ≠ 0 := by
    rw [entry,idx_eta]; exact mem_support_iff.mp hm
  rw [← coeffX_coeff,coeffX_vertical] at hv
  split at hv
  · rw [wt_axis]; omega
  simp at hv

theorem reflected_source (ht : Moment.Box T 24 10) (hu : Moment.Box U 36 15)
    (hj : localJac 4 6 T U = C J*x K^9*vertical D) :
    Moment.Order (Moment.turn 10 24 (cross 10 T)) (Moment.turn 15 36 (cross 15 U)) 20 30 (-1) := by
  have hv : Bound (axis 0) (localJac 4 6 T U) 9 := by
    rw [hj]
    exact (((bound_x K _).pow 9).C_mul J).mul (vertical_axis D)
  have h₁ : axis 0 = inward 0 (-1) := by ext i; fin_cases i <;> simp [axis]
  have h₂ : Bound (inward 0 (-1)) T 24 := h₁ ▸ ht.left
  have h₃ : Bound (inward 0 (-1)) U 36 := h₁ ▸ hu.left
  have he := reindex_inward h₂ h₃ 4 6
  rw [← h₁,reindex_int_mul] at he
  erw [Moment.Order,turn_cross ht,turn_cross hu]
  change x K^51 ∣ localJac (-1*4+24) (-1*6+36) (reindex _ 24 _ _) (reindex _ 36 _ _)
  rw [he]
  apply dvd_mul_of_dvd_right
  apply x_pow_dvd
  intro d hd
  obtain ⟨u,hu,rfl⟩ := reindex_hit hd
  have hh := hv u hu
  rw [idx_left]; omega

theorem pole_box (B : K) (j : ℕ) : Moment.Box (pole B^j) 0 j := by
  have hl : Bound (axis 0) (pole B) 0 := (bound_y _ _).sub (bound_C _ _)
  exact ⟨(hl.pow j).mono (by simp),((pole_bound B).pow j).mono (by simp)⟩

theorem reflected_power (ht : Moment.Box T 24 10) (hu : Moment.Box U 36 15)
    (hj : localJac 4 6 T U = C J*x K^9*vertical D) (B : K) :
    Moment.Power (Moment.turn 10 24 (cross 10 T))
      (Moment.turn 15 45 (pole B^9*cross 15 U)) 20 30 (-1) := by
  refine ⟨_,30,1,?_,rfl,reflected_source ht hu hj⟩
  rw [pow_one]
  change _ ∣ Moment.turn (0+15) (9+36) _
  erw [(pole_box B 9).turn_mul (cross_box hu)]
  exact dvd_mul_left _ _

open Moment (hankel skew)

theorem limits [CharZero K] [IsAlgClosed K] (ht : Moment.Box T 24 10) (hu : Moment.Box U 36 15)
    (hj : localJac 4 6 T U = C J*x K^9*vertical D)
    (hp : (slice (cross 10 T) 24).eval 0 = 1)
    (hz : Moment.Box W 9 21) (hw : x K^10 ∣ pole B^9*cross 15 U-cross 10 T*W) :
    (coeffX W 6).natDegree ≤ 9 ∧ ((coeffX W 6).coeff 9 ≠ 0 →
      (hankel (coeffX W 6) (coeffX W 7) (coeffX W 8)).natDegree ≤ 14 ∧
      (skew (coeffX W 6) (coeffX W 7) (coeffX W 8) (coeffX W 9)).natDegree ≤ 21) := by
  have h₀ : Moment.Box (cross 10 T) 10 24 := cross_box ht
  have h₁ : Moment.Box (pole B^9*cross 15 U) 15 45 := (pole_box B 9).mul (cross_box hu)
  have hm := Moment.read_four h₀ h₁ hz (by decide) rfl rfl hw
  have hr (i j : ℕ) (hi : i ≤ 9) (he : 9-i = j) :
      slice (Moment.turn 9 21 W) j = Polynomial.reflect 21 (coeffX W i) :=
    he ▸ hz.reflection hi
  rw [hr 6 3 (by decide) rfl,hr 7 2 (by decide) rfl,hr 8 1 (by decide) rfl,
    hr 9 0 (by decide) rfl] at hm
  have hh := hm.degrees (by decide) (h₀.turn_top hp) (reflected_power ht hu hj B)
    (by decide) (i := 12) (by decide) (k := 2) (by decide) rfl
    (hz.right.horizontal_degree 6) (hz.right.horizontal_degree 7)
    (hz.right.horizontal_degree 8) (hz.right.horizontal_degree 9)
  rw [Polynomial.coeff_reflect,Polynomial.revAt_le (by decide : 12 ≤ 21)] at hh
  exact hh

end J2.TwoFiftyFive.Nine

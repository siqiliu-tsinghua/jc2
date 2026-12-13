module

public import J2.Univariate.ClockRoots

/-! # Commuting leading rows at arbitrary integer levels -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {f g h : Polynomial K} {A B D : ℤ}

/-- The equation resulting from a vanishing local leading bracket. -/
def RowRel (A B : ℤ) (f g : Polynomial K) : Prop :=
  (A:Polynomial K)*f*derivative g = (B:Polynomial K)*g*derivative f

theorem RowRel.mul (e : RowRel A B f g) (e' : RowRel A D f h) :
    RowRel A (B+D) f (g*h) := by
  unfold RowRel at *
  rw [Int.cast_add,derivative_mul]
  linear_combination h*e + g*e'

theorem RowRel.pow (e : RowRel A B f g) (r : ℕ) :
    RowRel A (r*B) f (g^r) := by
  induction r with
  | zero => simp [RowRel]
  | succ r ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul e

theorem RowRel.C_mul (e : RowRel A B f g) (c : K) :
    RowRel A B f (C c * g) := by
  unfold RowRel at *
  rw [derivative_mul,derivative_C,zero_mul,zero_add]
  linear_combination C c * e

theorem rowRel_C (A : ℤ) (f : Polynomial K) (c : K) : RowRel A 0 f (C c) := by
  simp [RowRel]

variable [CharZero K]

theorem univ_dvd_derivative (h : f ∣ derivative f) : derivative f = 0 := by
  by_contra hn
  exact (natDegree_derivative_lt (mt derivative_eq_zero.mpr hn)).not_ge
    (natDegree_le_of_dvd h hn)

theorem proportional_polynomials (hf : f ≠ 0) (hg : g ≠ 0)
    (he : f*derivative g = g*derivative f) :
    ∃ c : K, c ≠ 0 ∧ g = C c * f := by
  obtain ⟨p,q,d,hr,rfl,rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors f hf g
  have hd := left_ne_zero_of_mul hf
  have e : p * derivative q = q * derivative p := by
    rw [derivative_mul,derivative_mul] at he
    apply mul_left_cancel₀ (mul_ne_zero hd hd)
    linear_combination he
  have hp := univ_dvd_derivative (hr.dvd_of_dvd_mul_left (e ▸ dvd_mul_right p (derivative q)))
  have hq := univ_dvd_derivative
    (hr.symm.dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_right q (derivative p)))
  obtain ⟨a,ha⟩ : ∃ a : K, p = C a := ⟨_,eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hp)⟩
  obtain ⟨b,hb⟩ : ∃ b : K, q = C b := ⟨_,eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hq)⟩
  have na : a ≠ 0 := fun hz => hf (by rw [ha,hz,map_zero,mul_zero])
  have nb : b ≠ 0 := fun hz => hg (by rw [hb,hz,map_zero,mul_zero])
  exact ⟨b/a,div_ne_zero nb na,by rw [ha,hb,mul_left_comm,← map_mul,div_mul_cancel₀ _ na]⟩

theorem RowRel.nonneg (e : RowRel A B f g) (ha : 0 < A) (hf : f ≠ 0)
    (hg : g ≠ 0) (hd : 0 < f.natDegree) : 0 ≤ B := by
  by_contra! hb
  have e' := ((show RowRel A A f f from rfl).pow (-B).toNat).mul (e.pow A.toNat)
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr hb.le),Int.toNat_of_nonneg ha.le,
    show -B*A + A*B = 0 by ring] at e'
  unfold RowRel at e'
  rw [Int.cast_zero,zero_mul,zero_mul] at e'
  have hh := (mul_eq_zero.mp e').resolve_left
    (mul_ne_zero (Int.cast_ne_zero.mpr ha.ne') hf)
  have h₀ := derivative_eq_zero.mp hh
  rw [natDegree_mul (pow_ne_zero _ hf) (pow_ne_zero _ hg),natDegree_pow] at h₀
  have := Nat.mul_pos (show 0 < (-B).toNat by omega) hd
  omega

theorem RowRel.proportional (e : RowRel A B f g) (ha : 0 < A) (hf : f ≠ 0)
    (hg : g ≠ 0) (hd : 0 < f.natDegree) :
    ∃ c : K, c ≠ 0 ∧ g ^ A.toNat = C c * f ^ B.toNat := by
  have hb := e.nonneg ha hf hg hd
  apply proportional_polynomials (pow_ne_zero _ hf) (pow_ne_zero _ hg)
  apply mul_left_cancel₀ (mul_ne_zero hf hg)
  calc
    _ = f^B.toNat * f * (g * derivative (g^A.toNat)) := by ring
    _ = g^A.toNat * g * (f * derivative (f^B.toNat)) := by
      rw [scaled_derivative_pow,scaled_derivative_pow,
        show (A.toNat:Polynomial K) = (A:Polynomial K) by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg ha.le],
        show (B.toNat:Polynomial K) = (B:Polynomial K) by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg hb]]
      unfold RowRel at e
      linear_combination f^B.toNat*g^A.toNat * e
    _ = _ := by ring

end J2

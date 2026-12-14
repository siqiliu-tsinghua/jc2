module

public import J2.Poles.OuterClock

/-! # Integral poles of the negative clock on arbitrary exterior faces -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {n E F c : ℕ} {J : K} {w : Weight} {L : ℤ}

/-- An intermediate face may have a smaller vertical degree than the
original column. The negative clock uses its actual weighted degree L. -/
theorem outer_face_pole_of_bound (hj : localJac E F P Q = MvPolynomial.C J*x K^n)
    (hn : J ≠ 0) (hc : n+c = E+F)
    (hx : 0 < w 0) (hd : w 0*E < L)
    (hy : (w 1-w 0*c)*(faceCol w L P).natDegree < L-w 0*E)
    (ht : Top w P L) (hm : 0 < (faceCol w L P).natDegree)
    (hh : ∀ z, (faceCol w L P).rootMultiplicity z ≠ (faceCol w L P).natDegree) :
    w 1 < w 0*c ∧ ∃ z : K, 0 < (faceCol w L P).rootMultiplicity z ∧
      (L-w 0*E) ∣ (w 0*c-w 1)*(faceCol w L P).rootMultiplicity z := by
  have hq : Q ≠ 0 := by
    rintro rfl
    simp only [localJac,radial,map_zero,mul_zero,sub_zero] at hj
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hn)
      (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hj.symm
  obtain ⟨r,hr⟩ := top_exists w hq
  let D := (L-w 0*E).toNat
  let N := r.toNat
  let S := (N:ℤ)+w 0*F
  have hD : (D:ℤ) = L-w 0*E := Int.toNat_of_nonneg (by omega)
  have hS : Bound w Q S := hr.bound.mono
    ((Int.self_le_toNat r).trans (le_add_of_nonneg_right (by positivity)))
  have hu : w 1-w 0*c < D := by
    by_cases hl : w 1-w 0*c < 0
    · omega
    exact (le_mul_of_one_le_right (by omega) (show (1:ℤ) ≤ (faceCol w L P).natDegree by omega)).trans_lt
      (hy.trans_eq hD.symm)
  have hw : w = inward (-(w 1)) (-(w 0)) := by funext i; fin_cases i <;> simp
  have hj' := inward_source (show Bound (inward (-(w 1)) (-(w 0))) P L from
    by rw [← hw]; exact ht.bound) (show Bound (inward (-(w 1)) (-(w 0))) Q S from by rwa [← hw]) hj
  have h₁ : -(w 0)*E+L = (D:ℤ) := by rw [hD]; ring
  have h₂ : -(w 0)*F+S = (N:ℤ) := by unfold S; ring
  have h₃ : L+S+ -(w 1)+ -(w 0)*n = D+(N:ℤ)-(w 1-w 0*c) := by
    unfold S
    rw [hD]
    have ht' : (n:ℤ)+c = E+F := by exact_mod_cast hc
    linear_combination -(w 0)*ht'
  rw [← hw,h₁,h₂,h₃] at hj'
  have h₄ : (D:ℤ)+N-↑((D:ℤ)+N-(w 1-w 0*c)).toNat = w 1-w 0*c := by omega
  have hb : border (reindex w L 1 P) = faceCol w L P :=
    ht.bound.border_reindex _
  have h₅ := outer_alternative (by rw [hb]; exact hm) hj'
    (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hn) (by omega)
    (by rw [h₄,hb,hD]; exact hy)
    (by intro z hz; rw [hb] at hz; exact hh z hz)
  rw [hb,hD] at h₅
  refine ⟨by omega,?_⟩
  obtain ⟨z,hz,hz'⟩ := h₅.2
  exact ⟨z,hz,by convert hz' using 2; omega⟩

theorem outer_face_pole (hj : localJac E F P Q = MvPolynomial.C J*x K^n)
    (hn : J ≠ 0) (hc : n+c = E+F)
    (hx : 0 < w 0) (hy : w 1 < w 0*c) (hd : w 0*E < L)
    (ht : Top w P L) (hm : 0 < (faceCol w L P).natDegree)
    (hh : ∀ z, (faceCol w L P).rootMultiplicity z ≠ (faceCol w L P).natDegree) :
    ∃ z : K, 0 < (faceCol w L P).rootMultiplicity z ∧
      (L-w 0*E) ∣ (w 0*c-w 1)*(faceCol w L P).rootMultiplicity z := by
  exact (outer_face_pole_of_bound hj hn hc hx hd
    (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _))
      (by omega)) ht hm hh).2

end J2.Poles

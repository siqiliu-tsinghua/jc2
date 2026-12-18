module

public import J2.Eight360.Shift

/-! # Divisibility from coprime orders of extremal principal determinants -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial
open scoped Classical

open Residue Minors
variable {K : Type*} [Field K] {P Q : Plane K} {a b h : ℕ} {J : K}

/-- One of the first three minors reaches the valuation bound at infinity. -/
def Tight (P Q : Plane K) (h : ℕ) : Prop := ∃ B M i,
  Table P Q B 60 5000 2 M ∧ border B = X^60 ∧
  (principal M h).det.coeff i ≠ 0 ∧ i ≤ 120*h+4*h*h

def Joint (P Q : Plane K) : Prop := Tight P Q 1 ∨ Tight P Q 2 ∧ Tight P Q 3

theorem Tight.move (t : Tight P Q h) (hh : 1 ≤ h) (hu : h ≤ 3)
    (ha : 0 < a) (z : K) :
    Tight (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) h := by
  obtain ⟨B,M,i,ht,hb,hi,hl⟩ := t
  have hg : translateY (C z*X^a) = subst (x K) (shiftY a z) := by simp [translateY,shiftY]
  obtain ⟨L,ht',he⟩ := shift ht (by decide) (C z*X^a)
  rw [hg] at ht'
  have hy : border (shiftY a z) = X := by simp [shiftY,ha.ne']
  exact ⟨_,_,_,ht',by simp [border_subst,hy,hb],by rw [he h hh hu]; exact hi,hl⟩

theorem Joint.move (t : Joint P Q) (ha : 0 < a) (z : K) :
    Joint (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) := by
  rcases t with t|⟨t,t'⟩
  · exact Or.inl (t.move (by decide) (by decide) ha z)
  exact Or.inr ⟨t.move (by decide) (by decide) ha z,t'.move (by decide) (by decide) ha z⟩

theorem Tight.starts (t : Tight P Q h) : Starts P 60 := by
  obtain ⟨B,M,i,ht,hb,_⟩ := t
  obtain ⟨R,hr,_⟩ := ht 0 (by decide)
  exact hr.starts (by decide) hb (by decide)

variable [CharZero K] [IsAlgClosed K]

theorem Tight.divides (t : Tight P Q h) (hh : 1 ≤ h) (hu : h ≤ 3)
    (hj : localJac 240 360 P Q = MvPolynomial.C J*x K^598)
    (ha : 0 < a) (hb : 0 < b) (hl : a*60 < b*240)
    (hw : Bound (inward a b) P (-((a:ℤ)*60))) (z : K) :
    60 ∣ h*(col (front P 60 a b)).rootMultiplicity z := by
  obtain ⟨B,M,i,ht,hB,hi,hi'⟩ := t
  have hs : Source P Q 240 360 2 := ⟨J,hj⟩
  exact ht.allocation_at (by decide) hB (MomentOrder.ratio_of_source hs) (by decide)
    (by interval_cases h <;> norm_num at hi' ⊢ <;> omega)
    (I := (Fin.val : Fin h → ℕ)) (J := Fin.val) (fun r => by omega) (fun r => by omega)
    hi (by interval_cases h <;> norm_num at hi' ⊢ <;> omega) ha hb hl hw z

theorem Joint.divides (t : Joint P Q)
    (hj : localJac 240 360 P Q = MvPolynomial.C J*x K^598)
    (ha : 0 < a) (hb : 0 < b) (hl : a*60 < b*240)
    (hw : Bound (inward a b) P (-((a:ℤ)*60))) (z : K) :
    60 ∣ (col (front P 60 a b)).rootMultiplicity z := by
  rcases t with t|⟨t,t'⟩
  · simpa using t.divides (by decide) (by decide) hj ha hb hl hw z
  have h₂ := t.divides (by decide) (by decide) hj ha hb hl hw z
  have h₃ := t'.divides (by decide) (by decide) hj ha hb hl hw z
  exact (Nat.dvd_add_right h₂).mp (by rw [show 3 = 2+1 by decide,add_mul,one_mul] at h₃; exact h₃)

end J2.Eight360

module

public import J2.Twenty345.Reverse.Mixed
public import J2.Minors.Borders

/-! # The degree of the fifth determinant detects the half-integral split -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {w : Weight} {z : K} {r l a d n : ℕ}

private theorem square_five {p q : ℕ} (hs : p+q = 5) : 13 ≤ p*p+q*q := by
  obtain rfl : q = 5-p := by omega
  have : p ≤ 5 := by omega
  interval_cases p <;> decide

namespace Window
variable (g : Window P Q R f J l)
include g

theorem five (ht : Moments P Q T) (I D : Fin 5 → ℕ) :
    2*(block (forward T 40) I D).det.natDegree + (2*l-1)*13 ≤ 5*(10+l)+l*total I D := by
  have hw := g.width
  by_cases h : (block (forward T 40) I D).det = 0
  · rw [h,natDegree_zero]
    omega
  have hi := mt leadingCoeff_eq_zero.mp h
  let d := ∑ j, (I j + D j)
  have ha (i : Fin 5) : I i + D i ≤ d :=
    Finset.single_le_sum (f := fun j => I j + D j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨p,q,hp,hq⟩ := g.mixed ht
    (fun i => le_trans (Nat.le_add_right _ _) (ha i))
    (fun i => le_trans (Nat.le_add_left _ _) (ha i)) hi
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (square_five hp)) _) hq

theorem fifth_degree (ht : Moments P Q T) :
    (principalDet (forward T 40) 5).natDegree = if l = 1 then 31 else 30 := by
  have hp := g.five ht Fin.val Fin.val
  rw [show total (Fin.val : Fin 5 → ℕ) Fin.val = 20 by decide] at hp
  have hq := le_natDegree_of_ne_zero (g.toInput.fifth ht).2
  unfold principalDet at *
  split
  · rename_i hl
    subst l
    obtain ⟨a,ha,ha'⟩ := g.toInput.fourth ht
    obtain ⟨b,hb,hb'⟩ := g.toInput.sixth ht
    have hd : (principalDet (forward T 40) 4 * principalDet (forward T 40) (4+2)).natDegree = 63 := by
      rw [ha',show 4+2 = 6 by decide,hb',natDegree_mul (by simp [ha]) (by simp [hb]),
        natDegree_C_mul ha,natDegree_C_mul hb,natDegree_X_pow,natDegree_X_pow]
    rw [borders (by rw [ha'];simp [ha])] at hd
    have hh := (hd.ge.trans (natDegree_sub_le _ _)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
    have h₁ := g.five ht Fin.val (extra 4 1)
    have h₂ := g.five ht (extra 4 1) Fin.val
    have h₃ := g.five ht (extra 4 1) (extra 4 1)
    rw [show total Fin.val (extra 4 1) = 21 by decide] at h₁
    rw [show total (extra 4 1) Fin.val = 21 by decide] at h₂
    rw [show total (extra 4 1) (extra 4 1) = 22 by decide] at h₃
    unfold principalDet at hh
    norm_num at hp h₁ h₂ h₃ hh
    omega
  · have := g.width
    obtain rfl : l = 3 := by omega
    omega

end Window

end J2.Twenty345.Reverse

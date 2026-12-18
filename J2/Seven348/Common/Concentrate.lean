module

public import J2.Seven348.Common.Small
public import J2.Minors.RankOne

/-! # The cost of assigning a row to an eightfold group -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z r J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}

open Minors Hankel

omit [CharZero K] [IsAlgClosed K] in
theorem comparison (t : Minors.Table P Q R m N d M) (hn : 0 < N)
    (hp : border P ≠ 0) (z : K) :
    (border R).rootMultiplicity z ≤ (border P).rootMultiplicity z := by
  obtain ⟨_,h,_⟩ := t 0 (by omega)
  obtain ⟨V,_,Z,_,_,he,_⟩ := h.data
  have hb := border_of_pad he hn
  rw [map_mul] at hb
  exact rootMultiplicity_le_rootMultiplicity_of_dvd hp ⟨border V,hb⟩ z

/-- The available order forces at least one row into the main group.
The complement has only eightfold roots. -/
theorem concentrate (hk : 0 < k) (hl : 0 < l)
    (hkl : k+l = 48)
    (hc : c ≤ 0)
    (hs : Moment.Ratio P Q k F c)
    (t : Minors.Table P Q P 48 20000 2 M)
    (h0 : (border P).rootMultiplicity 0 = k)
    (hu : ∀ z : K, z ≠ 0 → (border P).rootMultiplicity z ≤ 8)
    (hn : n = 2 ∨ n = 3)
    (he : (k = 40 ∧ F = 348) ∨ (k = 32 ∧ F = 696))
    (ha : (principalDet M n).coeff (n*(F-k)+n*n) ≠ 0) :
    ∃ p j R A, ∃ I H : Fin p → ℕ, Minors.Table P Q R k 20000 2 A ∧
      border R = X^k ∧ (∀ r, I r ≤ 2) ∧ (∀ r, H r ≤ 2) ∧
      (block A I H).det.coeff j ≠ 0 ∧ (p = 1 ∨ p = 2 ∨ p = 3) ∧
      (k = 40 → j ≤ 308*p+p*p) ∧ (k = 32 → j ≤ 664*p+p*p+1) := by
  have hh (r : Fin n) : r.val ≤ 2 := by omega
  have hi : n*(F-k)+n*n < 20000 := by
    rcases hn with rfl | rfl <;> rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [← hkl] at t
  obtain ⟨p,q,j,b,r,s,w,x,D,G,A,H,hp,hj,td,tg,hd,hg,ha',hb⟩ :=
    t.select hk hl h0 hi hh hh ha
  have hs' (z : K) : (border G).rootMultiplicity z ≤ 8 := by
    by_cases hz : z = 0
    · rw [hz,rootMultiplicity_eq_zero hg]; decide
    obtain ⟨_,tr,_⟩ := t 0 (by decide)
    exact (comparison tg (by decide) tr.monic.border_ne z).trans (hu _ hz)
  have hprec : n*(F-k)+n*n < 3000 := by
    rcases hn with rfl | rfl <;> rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hprec' : (n+2*2+1)*k ≤ 320 := by
    rcases hn with rfl | rfl <;> rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have h₁ := td.order hk hs
    ((mul_nonpos_of_nonpos_of_nonneg hc (Int.natCast_nonneg k)).trans (Int.natCast_nonneg k))
    (by have := Nat.mul_le_mul_right k (show p+2*2+1 ≤ n+2*2+1 by omega); omega)
    (fun i => hh (r i)) (fun i => hh (s i)) ha'
  have h₂ := small l tg hs' hl hs
    ((mul_nonpos_of_nonpos_of_nonneg hc (Int.natCast_nonneg l)).trans (Int.natCast_nonneg k))
    (by have := Nat.mul_le_mul_right k (show q+2*2+1 ≤ n+2*2+1 by omega); omega)
    (fun i => hh (w i)) (fun i => hh (x i)) hb
  rw [map_zero,sub_zero] at hd
  refine ⟨p,j,D,A,Fin.val ∘ r,Fin.val ∘ s,td,hd,fun i => hh _,fun i => hh _,ha',?_⟩
  unfold Minors.Order at h₁
  have : p ≤ 3 := by omega
  rcases hn with rfl | rfl <;> rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num at h₁ h₂ hj ⊢ <;> interval_cases p <;> norm_num at h₁ ⊢ <;> omega

end J2.Seven348.Common

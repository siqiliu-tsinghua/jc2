module

public import J2.ThreeEightyNine.TwoGap

/-! # The four remaining early slopes at the central point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

namespace Central

theorem first_limit (hk : 0 < k) (hl : k ≤ 30) (ho : 6 ∣ k)
    (hi : 0 < i) (hj : 0 < j)
    (he : (j:ℤ)*24 ≤ (j*(2:ℤ)-↑(i*(k/12)))*k) :
    i*k < j*24 ∧ 1 < j := by
  have h : k = 6 ∨ k = 12 ∨ k = 18 ∨ k = 24 ∨ k = 30 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num at he <;> omega

theorem possibilities (hk : 0 < k) (hl : k ≤ 30) (ho : 6 ∣ k)
    (hi : 0 < i) (hj : 0 < j)
    (he : (j:ℤ)*24 ≤ (j*(2:ℤ)-↑(i*(k/12)))*k)
    (hc : i.Coprime j) (hs : 6*spacing i j ≤ k) :
    (k = 18 ∧ i = 2 ∧ j = 3) ∨ (k = 24 ∧ i = 1 ∧ j = 2) ∨
    (k = 30 ∧ i = 1 ∧ j = 2) ∨ (k = 30 ∧ i = 2 ∧ j = 5) := by
  have h : k = 6 ∨ k = 12 ∨ k = 18 ∨ k = 24 ∨ k = 30 := by omega
  have hn : ¬ (i = 2 ∧ j = 4) := by
    rintro ⟨rfl,rfl⟩
    exact (by decide : ¬ Nat.Coprime 2 4) hc
  unfold spacing at hs
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num at he <;> split at hs <;> omega

theorem impossible (hk : 0 < k) (hl : k ≤ 30) (ho : 6 ∣ k)
    (hi : 0 < i) (hj : 0 < j)
    (he : (j:ℤ)*24 ≤ (j*(2:ℤ)-↑(i*(k/12)))*k)
    (hc : i.Coprime j) (hs : 6*spacing i j ≤ k)
    (hv : 6 ∣ n)
    (hr : 6*spacing i j+n ≤ k ∨ spacing i j*n ≤ k)
    (hw : (↑(j*24-i*k:ℕ):ℤ) ≤
      ((↑(j*24-i*k:ℕ):ℤ)+↑(j*752+i*(k-1):ℕ)-↑(j*774:ℕ)-↑(i*(k/12):ℕ))*n) :
    False := by
  rcases possibilities hk hl ho hi hj he hc hs with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    norm_num [spacing] at hr hw <;> omega

end Central

end J2.ThreeEightyNine.Eights

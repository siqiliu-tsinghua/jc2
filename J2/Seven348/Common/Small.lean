module

public import J2.Seven348.Input
public import J2.Minors.Allocation

/-! # A linear bound when every local mass is at most eight -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

open Minors Moment Hankel
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {m N d E F : ℕ} {c : ℤ}

theorem small (m : ℕ) :
    ∀ {B : Plane K} {M : ℕ → K[X]} {n i : ℕ} {I J : Fin n → ℕ},
    Minors.Table P Q B m N d M → (∀ z, (border B).rootMultiplicity z ≤ 8) →
    0 < m → Ratio P Q E F c → c*m ≤ E → i+(n+2*d+1)*E < N →
    (∀ r, I r ≤ d) → (∀ s, J s ≤ d) → (block M I J).det.coeff i ≠ 0 →
    (n:ℤ)*E ≤ ((n:ℤ)*E+i-n*F)*8 := by
  induction m using Nat.strong_induction_on with
  | h m smaller =>
    intro B M n i I J t ht hm hs hc hi hI hJ ha
    obtain ⟨R,tr,_⟩ := t 0 (by omega)
    rcases factor_or_pure hm tr.monic with e|⟨k,l,u,v,rfl,hk,hl,hu,hu',hv,hv',he,hcop⟩
    · obtain ⟨z,hz⟩ := e
      have hh := ht z
      rw [hz,rootMultiplicity_X_sub_C_pow] at hh
      have hu := t.order hm hs hc hi hI hJ ha
      unfold Minors.Order at hu
      have hl : (0:ℤ) ≤ (n:ℤ)*E+i-n*F :=
        nonneg_of_mul_nonneg_left ((by positivity : (0:ℤ) ≤ (n:ℤ)*n*E).trans hu) (by omega)
      have h₁ := mul_le_mul_of_nonneg_left (show (m:ℤ) ≤ 8 by omega) hl
      have h₂ := mul_le_mul_of_nonneg_right
        (Int.ofNat_le.mpr (show n ≤ n*n by exact Nat.le_mul_self n)) (Int.natCast_nonneg E)
      push_cast at h₂
      exact h₂.trans (hu.trans h₁)
    obtain ⟨D,G,A,H,td,tg,ed,eg,hsum⟩ :=
      t.group hk hl hu hu' hv hv' he hcop (by omega)
    have hsum' (r s) : X^N ∣ block M I J r s-(block A I J+block H I J) r s :=
      hsum (I r+J s) (by specialize hI r; specialize hJ s; omega)
    rw [coeff_congr hsum' (by omega : i < N)] at ha
    obtain ⟨p,q,a,b,r,s,w,x,rfl,rfl,ha,hb⟩ := split ha
    have hp := smaller k (by omega) (I := I ∘ r) (J := J ∘ s) (i := a)
      td (fun z => by rw [ed]; exact (rootMultiplicity_le_rootMultiplicity_of_dvd tr.monic.border_monic.ne_zero
        (show u ∣ border B by rw [he]; exact dvd_mul_right _ _) z).trans (ht z)) hk hs (less_count hc (by omega))
      (by have := Nat.mul_le_mul_right E (show p+2*d+1 ≤ p+q+2*d+1 by omega); omega)
      (fun j => hI _) (fun j => hJ _) ha
    have hq := smaller l (by omega) (I := I ∘ w) (J := J ∘ x) (i := b)
      tg (fun z => by rw [eg]; exact (rootMultiplicity_le_rootMultiplicity_of_dvd tr.monic.border_monic.ne_zero
        (show v ∣ border B by rw [he]; exact dvd_mul_left _ _) z).trans (ht z)) hl hs (less_count hc (by omega))
      (by have := Nat.mul_le_mul_right E (show q+2*d+1 ≤ p+q+2*d+1 by omega); omega)
      (fun j => hI _) (fun j => hJ _) hb
    push_cast
    linear_combination hp+hq

end J2.Seven348.Common

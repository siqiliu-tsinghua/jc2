module

public import J2.CommonRow.First
public import J2.Residue.Lead
public import J2.GD.Orders
public import J2.Approx.DoubleWidth

/-! # First error and tangent identities for a square and a cube -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue

variable {K : Type*} [Field K] {P Q T S U V W : Plane K}
    {a b c d u v t r z J : K} {f g : Polynomial K} {m n e k i j : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

def tangent (T P Q : Plane K) := 2*Q-3*P*T+T^3
def partner (T P Q : Plane K) := 2*Q+3*P*T-T^3

theorem tangent_identity (T P Q : Plane K) :
    tangent T P Q*partner T P Q = 4*(Q^2-P^3)+(P-T^2)^2*(4*P-T^2) := by
  unfold tangent partner
  ring

variable [CharZero K]

theorem tangent_dvd (hp : border P = f^2) (hq : border Q = f^3) (ht : border T = f)
    (hf : f ≠ 0) (he : x K^(i*2) ∣ Q^2-P^3) (hr : x K^i ∣ P-T^2) :
    x K^(i*2) ∣ tangent T P Q := by
  have hh : border (partner T P Q) = 4*f^3 := by
    simp only [partner,map_add,map_sub,map_mul,map_ofNat,map_pow,hp,hq,ht]
    ring
  apply x_pow_cancel_left (show border (partner T P Q) ≠ 0 by rw [hh]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hf))
  rw [tangent_identity]
  refine dvd_add (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_left ?_ _)
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd hr _

theorem square_error (hp : border P = f^2) (hq : border Q = f^3) (ht : border T = f)
    (hf : f ≠ 0) (he : x K^(i*2+1) ∣ Q^2-P^3) (hr : P-T^2 = x K^i*U) :
    f ∣ (border U)^2 := by
  obtain ⟨V,hv⟩ := tangent_dvd hp hq ht hf
    ((pow_dvd_pow _ (Nat.le_succ _)).trans he) ⟨U,hr⟩
  obtain ⟨W,hw⟩ := he
  have hh : V*partner T P Q = 4*x K*W+U^2*(4*P-T^2) := by
    apply mul_left_cancel₀ (pow_ne_zero (i*2) (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
    have hid := tangent_identity T P Q
    rw [hv,hw,hr,pow_succ,mul_pow,← pow_mul] at hid
    linear_combination hid
  have hb := congrArg border hh
  simp only [partner,map_add,map_sub,map_mul,map_ofNat,map_pow,hp,hq,ht,border_x] at hb
  have hs : 3*(border U)^2 = f*(4*border V) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hf)
    linear_combination -hb
  have hh : (3:K[X]) ≠ 0 := by norm_num
  have hi : (3:K[X])*C (3:K)⁻¹ = 1 := by
    rw [← show C (3:K) = 3 by rw [map_ofNat],← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  exact ⟨(4*border V)*C (3:K)⁻¹,by
    apply mul_left_cancel₀ hh
    rw [hs,← mul_assoc f (4*border V),mul_left_comm (3:K[X]),hi,mul_one]⟩

set_option maxHeartbeats 650000 in
theorem lift_square [IsAlgClosed K] (hf : f.Monic) (hd : f.natDegree = m)
    (hm : 0 < m) (hs : ∀ w, f.rootMultiplicity w ≤ 1) (hp : border P = f^2)
    (hq : border Q = f^3) {γ : ℕ} (hg : 0 < γ) (hl : Level (dir 1 γ) P (2*m))
    (he : x K^(n*2) ∣ Q^2-P^3) :
    ∃ T : Plane K, border T = f ∧ Level (dir 1 γ) T m ∧ MonicY T m ∧
      x K^n ∣ P-T^2 ∧ x K^(n*2) ∣ tangent T P Q := by
  have hp' : MonicY P (2*m) :=
    Approx.monic_level hl (by exact_mod_cast hg) (hp.symm ▸ hf.pow 2) (by rw [hp,natDegree_pow,hd])
  obtain ⟨T,hT,ht,low⟩ := hp'.free_root (m := m) (γ := γ) hl hm
  have ht₀ := hT.border_sqrt hd hf hm hp low
  suffices hv : x K^n ∣ P-T^2 from
    ⟨_,ht₀,ht,hT,hv,tangent_dvd hp hq ht₀ hf.ne_zero he hv⟩
  by_cases hz : P-T^2 = 0
  · rw [hz]; exact dvd_zero _
  obtain ⟨i,U,hr,hu⟩ := first_nonzero_row hz
  by_cases hi : n ≤ i
  · rw [hr]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  have he' := square_error hp hq ht₀ hf.ne_zero
    ((pow_dvd_pow (x K) (show i*2+1 ≤ n*2 by omega)).trans he) hr
  have hh : f ∣ border U := by
    apply GD.dvd_of_orders hf.ne_zero
    intro w
    have h₁ := rootMultiplicity_le_rootMultiplicity_of_dvd (pow_ne_zero 2 hu) he' w
    rw [order_pow hu] at h₁
    have := hs w
    omega
  have hd' := natDegree_le_of_dvd hh hu
  have hv := (entry_row U i _).trans_ne
    (show (border U).coeff (border U).natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hu)
  rw [← hr] at hv
  have hlow := low _ (MvPolynomial.mem_support_iff.mpr hv)
  rw [wt_axis,idx_right] at hlow
  omega

end J2.CommonRow

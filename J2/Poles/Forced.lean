module

public import J2.Poles.Split

/-! # Recovering a forced terminal slope and a column with two roots -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {r s D c k a b : ℕ}

theorem Chart.forced [CharZero K] [IsAlgClosed K] (h : Chart P Q r s D c k)
    (hn : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : Nat.Coprime a b) (he : b*((r+s)*D-c) = a*((r+s)*k-1)) :
    ∃ U V, Shifts r s c k P Q U V ∧ Chart U V r s D c k ∧ Tie U V r s k a b := by
  obtain ⟨U,V,i,j,d,e,path,h',t,u,hc',_⟩ := h.terminal hn
  have hh := u.critical_eq hc' h.bound (Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp)
  have hk : 0 < (r+s)*k-1 := by
    have hl := Nat.le_mul_of_pos_right (r+s) h.kp
    have := h.left
    omega
  have he' : j*a = i*b := by
    apply Nat.mul_right_cancel hk
    rw [mul_assoc,← he,mul_left_comm,hh,mul_assoc,mul_left_comm]
  obtain ⟨rfl,rfl⟩ := reduced_unique t.ap t.coprime hc he'
  exact ⟨U,V,path,h',t⟩

open Polynomial in
theorem two_roots {f : Polynomial K} {z : K} (hf : f.Monic) (hz : z ≠ 0)
    (hd : f.natDegree = a+b) (h₀ : f.rootMultiplicity 0 = a)
    (ht : f.rootMultiplicity z = b) : f = X^a*(X-C z)^b := by
  have hp := pow_rootMultiplicity_dvd f 0
  have hq := pow_rootMultiplicity_dvd f z
  rw [h₀,map_zero,sub_zero] at hp
  rw [ht] at hq
  have hc := Residue.coprime_linear (v := (X-C z)) (z := 0) (by simp [hz])
  rw [map_zero,sub_zero] at hc
  have h₁ := monic_X_pow (R := K) a
  have h₂ := (monic_X_sub_C z).pow b
  exact (eq_of_monic_of_dvd_of_natDegree_le (h₁.mul h₂) hf
    (hc.pow.mul_dvd hp hq) (by rw [hd,natDegree_mul h₁.ne_zero h₂.ne_zero]; simp))

end J2

module

public import J2.Moment.Bound

/-! # Clearing a quotient with several exceptional poles -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {N m e f u v r : ℕ} {c : ℤ}

/-- A weight test for every pole, allowing several poles to use
the same zoom and the rest to use the differential inequality. -/
theorem quiet_of_charts (hp : MonicY P m) (hm : 0 < m)
    (hu : 0 < u) (hv : 0 < v) (hs : PowerSource P Q e f c)
    (hc : ∀ z : K, ∀ k : ℕ, 0 < k → (border P).rootMultiplicity z = k →
      (Bound (inward u v) (center z P) (-((u:ℤ)*k)) ∧
        Bound (inward u v) (center z Q) (-(r:ℤ)) ∧ ∀ i < N, v*i+u*(k-1) < r) ∨
      (c*k ≤ e ∧ ∀ i < N, ((e:ℤ)+i-f)*k < e)) :
    Quiet P Q m N := by
  intro L T hr i hi
  let n := i+2*e+u*m+r+1
  have hn : i+2*e+u*m+r < n := Nat.lt_succ_self _
  have h := whole hp hr (show P ∣ L*Q-(L*Q-P*T) by rw [sub_sub_cancel]; exact dvd_mul_right _ _) n
  by_contra he
  obtain ⟨z,k,U,W,hk,hl,hz,hw,ht,hw'⟩ := h.pole hm (by omega : i < n) he
  rcases hc z k hk hz with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂⟩
  · have hx := hw.zoom hk ht hu hv h₁ (show u*k+r ≤ v*n by
      have := Nat.mul_le_mul_left u hl
      exact le_trans (by omega) (Nat.le_mul_of_pos_left n hv))
    have hd : x K^r ∣ zoom u v (center z (L*Q)) := by
      rw [map_mul,map_mul,zoom_eq h₂]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have ht' := hx.cancel (h₃ i hi) ((pow_dvd_pow _ (h₃ i hi)).trans hd)
    rw [entry_zoom u hv] at ht'
    exact hw' ht'
  obtain ⟨A,d,p,hA,hf,hj⟩ := hs
  have hh : PowerSource P (L*Q) e f c :=
    ⟨A,d,p,dvd_mul_of_dvd_right hA _,hf,hj⟩
  exact not_le_of_gt (h₂ i hi) (hw.power_weight hk ht (by omega) hw' (hh.centered z) h₁)

end J2.Moment

module

public import J2.Approx.PartnerOrder
public import J2.Approx.DoubleTerm
public import J2.Residue.LinearWeight
public import J2.Residue.CarryPowers

/-! # Weighted powers through a split and exact comparison on the terminal edge -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V S T W : Plane K} {f : K[X]}
  {a b m n i j k q p r s c : ℕ} {z : K}

theorem Starts.ypow_mul (h : Starts P m) (k p : ℕ) :
    Starts (y K^k*P^p) (k+p*m) := by
  have hy : Starts (y K^k) k :=
    ⟨by rw [map_pow,border_y]; simp,by rw [map_pow,border_y,natTrailingDegree_X_pow]⟩
  exact hy.mul (h.pow p)

theorem Bound.ypow_mul (h : Bound (inward a b) P (-((a:ℤ)*m))) (k p : ℕ) :
    Bound (inward a b) (y K^k*P^p) (-((a:ℤ)*↑(k+p*m:ℕ))) := by
  apply (((bound_y _ _).pow k).mul (h.inward_power p)).mono
  rw [inward_one,Nat.cast_add]
  exact le_of_eq (by ring)

theorem Bound.focus_ypow_mul (h : Bound (inward a b) P (-((a:ℤ)*m))) (k p : ℕ) :
    focus a b (k+p*m) (y K^k*P^p) = y K^k*(focus a b m P)^p := by
  have ht : -((a:ℤ)*↑(k+p*m:ℕ)) = k*inward a b 1+p*(-((a:ℤ)*m)) := by
    rw [inward_one,Nat.cast_add,Nat.cast_mul]; ring
  rw [focus,ht,((bound_y _ _).pow k).reindex_mul (h.pow p),reindex_ypow,h.reindex_pow]
  rfl

theorem Bound.initial_ypow_mul (h : Bound (inward a b) P (-((a:ℤ)*m))) (k p : ℕ) :
    initialCol (y K^k*P^p) a b (k+p*m) = X^k*(initialCol P a b m)^p := by
  change border (focus _ _ _ _) = _
  rw [h.focus_ypow_mul,map_mul,map_pow,border_y,map_pow]
  rfl

variable [CharZero K] [IsAlgClosed K]

theorem PowerRow.unit_power (hr : PowerRow n (W*P^p) q f)
    (path : Shifts r s c k (center z P) Q U V) (hw : (border W).eval z ≠ 0)
    (hn : 1 < n) (hm : 0 < m) (hp : 0 < p) (hs : Starts U (n*m))
    (hb : Bound (inward a b) U (-((a:ℤ)*↑(n*m:ℕ)))) (hb' : 0 < b) :
    (n-1)*(p*m) ≤ f.rootMultiplicity z ∨ a*(n*(p*m)) ≤ b*q+a*f.rootMultiplicity z := by
  have he := hr.at_center z
  rw [map_mul,map_pow] at he
  obtain ⟨T,ht,h'⟩ := he.with_factor path
  have ht' : (border T).eval 0 ≠ 0 := by
    rw [ht,border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]; exact hw
  have hu : Starts T 0 := ⟨fun h => ht' (by rw [h,eval_zero]),xt_zero ht'⟩
  have h₁ := hu.mul (hs.pow p)
  have h₂ := (nonpos T a b).mul (hb.inward_power p)
  rw [zero_add,mul_left_comm p] at h₁ h₂
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact h'.initial_order hn (Nat.mul_pos hp hm) h₁ h₂ hb'

/-- Read the first possible discrepancy on the terminal edge, including
the coefficient at the exact boundary of the available precision. -/
theorem Approx.terminal_rows (hp : Starts P (n*m))
    (hb : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ))))
    (hn : 1 < n) (hm : 0 < m) (ha : 0 < a) (hb' : 0 < b) (hc : a.Coprime b)
    (ht : a*m ≤ b*q) (he : P-S^n = x K^q*T) :
    ∃ R : K[X], R.natDegree ≤ m ∧ (∀ j ≤ m, ¬ b ∣ m-j → R.coeff j = 0) ∧
      (∀ j, a*(n*m) < b*q+a*j → (initialCol P a b (n*m)).coeff j = (R^n).coeff j) ∧
      ∀ j, b*q+a*j = a*(n*m) →
        (initialCol P a b (n*m)).coeff j-(R^n).coeff j = (border T).coeff j := by
  have hq : 0 < q := Nat.pos_of_mul_pos_left ((Nat.mul_pos ha hm).trans_le ht)
  have hs := starts_pow hp he hq hn.le
  have hw := hs.power_bound hp hm hn hb ⟨T,he⟩ ht hq
  refine ⟨initialCol S a b m,(hs.column_degree ha hb' hw).le,fun _ => hw.initial_gap hc,fun j hj => ?_,fun j hj => ?_⟩
  · rw [← hw.initial_power n]
    exact hb.initial_equal (hw.inward_power n) ⟨T,he⟩ hj
  rw [← hw.initial_power n,hb.initial_entry hb' hj,(hw.inward_power n).initial_entry hb' hj,
    ← entry_sub,he,entry_row]

end J2

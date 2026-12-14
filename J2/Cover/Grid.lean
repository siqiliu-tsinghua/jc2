module

public import J2.Cover.Cyclic
public import J2.Local.Grid
public import J2.Cluster.Focus

/-! # Cyclic action on the polynomial at a ramified split -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P : Plane K} {A b u E a m : ℕ} {t : ℤ}

/-- A grid congruence determines the cyclic action on the entire polynomial. -/
theorem Grid.character (h : Grid P A b t) (hb : 0 < b)
    (hu : b ∣ A+u) (ht : (b:ℤ) ∣ t-E) : Cover.Character u b E P := by
  intro z hz
  have hn : z ≠ 0 := fun he => one_ne_zero (hz.symm.trans (by rw [he,zero_pow hb.ne']))
  ext d
  rw [← idx_eta d]
  change entry _ _ _ = entry _ _ _
  rw [entry_dilate]
  by_cases hd : entry P (d 0) (d 1) = 0
  · rw [hd,mul_zero]
  rw [entry,idx_eta] at hd
  have he : d 0+u*d 1 ≡ E [MOD b] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    have hd' := h d (mem_support_iff.mpr hd)
    have hu' : (b:ℤ) ∣ A+(u:ℤ) := by exact_mod_cast hu
    rw [show (E:ℤ)-((d 0:ℤ)+u*d 1) =
      -((d 0:ℤ)-A*(d 1:ℤ)-t+(A+(u:ℤ))*d 1+(t-E)) by ring]
    exact dvd_neg.mpr (dvd_add (dvd_add hd' (dvd_mul_of_dvd_left hu' _)) ht)
  rw [← pow_mul,← pow_add,Cover.unity hz he,inv_mul_cancel₀ (pow_ne_zero _ hn),one_mul]

theorem Bound.focus_character (h : Bound (inward a b) P (-((a:ℤ)*m))) (hb : 0 < b)
    (hu : b ∣ a+u) (hm : b ∣ m) :
    Cover.Character u b 0 (Cluster.focus a b m P) := by
  have hg : Grid (Cluster.focus a b m P) a b (-((a:ℤ)*m)) := by
    simpa only [Cluster.focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
      Nat.mul_zero,mul_zero,zero_sub,mul_one] using! (grid_one P).zero_child h
  exact hg.character hb hu (by
    rw [Nat.cast_zero,sub_zero,dvd_neg]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hm : (b:ℤ) ∣ m) _)

end J2

module

public import J2.DoubleTests.Width
public import J2.Transfer.Cyclic
public import J2.Poles.ResidueCap

/-! # Cyclic symmetry fills the width at each root of the reverse polynomial -/

@[expose] public section
noncomputable section
namespace J2.DoubleTests
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z v : K}
    {m n r s D B c γ N i j a b l E F L H : ℕ}
    {d A : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem reverse_grid (hs : Grid P A d E) (hp : Level (dir 1 γ) P m)
    (ha : d ∣ γ+A) (he : m*γ = E+d*E) :
    Grid (invert γ m P) 0 d 0 := by
  intro e h
  obtain ⟨u,hu,rfl⟩ := reindex_hit h
  have ht : (m:ℤ)*γ = E+d*(E:ℤ) := by exact_mod_cast he
  have hu₁ := hp _ hu
  rw [dir_one] at hu₁
  rw [idx_left,Int.toNat_of_nonneg (sub_nonneg.mpr hu₁),wt_dir,
    mul_one,Nat.cast_zero,zero_mul,sub_zero,sub_zero,ht]
  obtain ⟨v,hv⟩ := hs _ hu
  obtain ⟨a,ha⟩ := ha
  have ha' : (γ:ℤ)+A = d*(a:ℤ) := by exact_mod_cast ha
  exact ⟨(E:ℤ)-v-a*(u 1:ℤ),by linear_combination -hv-(u 1:ℤ)*ha'⟩

omit [CharZero K] [IsAlgClosed K] in
theorem scale {k : ℕ} (h : Bound (inward d k) P (-((d:ℤ)*↑(E*k:ℕ)))) :
    Bound (inward ↑(d*E:ℕ) ↑(E*k:ℕ)) P (-(↑(d*E:ℕ)*↑(E*k:ℕ):ℤ)) := by
  intro u hu
  have hw := h _ hu
  rw [wt_inward] at hw ⊢
  push_cast at hw ⊢
  linear_combination (E:ℤ)*hw

theorem reverse_width (h : Data r s D c B γ P Q R f J)
    (hg : 0 < γ) (hc : γ ≤ c) (hco : D.Coprime c) (hl : D < B)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B)
    (hd : 0 < d) (hs : Grid P A d ↑(r*D:ℕ)) (ha : d ∣ γ+A)
    (he : r*B*γ = r*D+d*(r*D)) :
    Width (invert γ (r*B) P) (d*(r*D)) := by
  have hr : 0 < r := Nat.lt_trans (by decide) h.left
  have hp := Nat.mul_pos hr h.dp
  have hn := pow_ne_zero r h.monic.ne_zero
  have ht : Tall P (↑(r*D:ℕ)) c (f^r) := by
    refine ⟨by exact_mod_cast hp,by omega,layer_border h.first hn _,
      not_full_of_order hn (z := z) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero]; exact Nat.mul_pos hr hz
    · rw [order_pow h.monic.ne_zero,natDegree_pow,h.degree]; exact Nat.mul_lt_mul_of_pos_left hu hr
    · rw [natDegree_pow,h.degree]
      exact_mod_cast (Nat.mul_lt_mul_of_pos_left hl hr).trans_le (Nat.le_mul_of_pos_left _ (hg.trans_le hc))
  have hv := (h.outer_orders (hg.trans_le hc) hco hl hz hu).2
  have ho := top_of_mem h.table.first hv.vertex (by simp [wt_idx])
  have ho' : Top (dir 1 γ) P ↑(r*B*γ:ℕ) := by rw [Nat.cast_mul]; exact ho
  have hg' : Grid (reindex (dir 1 γ) ↑(r*B*γ:ℕ) 1 P) 0 d 0 := by
    rw [Nat.cast_mul]
    exact reverse_grid hs h.table.first ha he
  have hdiv (j : ℕ) (h₁ : (↑(r*D:ℕ):ℤ) ∣ ↑(s*D:ℕ)*(j:ℤ))
      (h₂ : (↑(r*D:ℕ):ℤ) ∣ c*(j:ℤ)) : r*D ∣ j := by
    rw [← Nat.cast_mul,Int.natCast_dvd_natCast] at h₁ h₂
    have h₃ : r ∣ s*j := by
      apply (mul_dvd_mul_iff_right h.dp.ne').mp
      rwa [mul_right_comm s]
    obtain ⟨l,rfl⟩ := h.coprime.dvd_of_dvd_mul_left h₃
    rw [mul_left_comm] at h₂
    exact Nat.mul_dvd_mul_left _ (hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hr.ne').mp h₂))
  intro w k hk hroot
  have hl' : (dir 1 γ) 0*↑(r*D:ℕ) < ↑(r*B:ℕ)*(dir 1 γ) 1 := by
    rw [dir_zero,one_mul,dir_one,← Nat.cast_mul]
    exact_mod_cast (Nat.mul_lt_mul_of_pos_left hl hr).trans_le (Nat.le_mul_of_pos_right _ hg)
  unfold invert at hroot ⊢
  rw [h.table.first.border_reindex] at hroot
  change (faceCol (dir 1 γ) (↑(r*B:ℕ)*(γ:ℤ)) P).rootMultiplicity w = k at hroot
  obtain ⟨l,rfl⟩ := hroot ▸ hv.orders (by simp [hg]) one_ne_zero hl' ho w
  rw [← Nat.cast_mul] at hroot ⊢
  apply scale
  exact Arc.cyclic_at ht (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.equation h.jn (by rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]) ho'
    (by omega) (by omega) hg' hd he hdiv hroot (Nat.pos_of_mul_pos_left hk)

end J2.DoubleTests

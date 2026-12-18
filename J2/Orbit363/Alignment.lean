module

public import J2.Orbit363.Children

/-! # Aligning the mirrored cubic through the second reverse chart -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



theorem moved_start (hs : Starts (center t P) m) (δ : K) : Starts (moved t δ P) m := by
  unfold moved
  constructor
  · rw [border_shear _ (by decide)]; exact hs.ne
  · rw [border_shear _ (by decide)]; exact hs.ord

theorem four (h : k*d = 4) : k*(22*d) = 88 := by rw [mul_left_comm,h]; decide

theorem fourWidth (h : k*d = 4) (hw : Bound (inward k 1) P (-88)) :
    Bound (inward (↑k) (↑(1:ℕ))) P (-((k:ℤ)*↑(22*d:ℕ))) := by
  rw [← Nat.cast_mul,four h]; exact hw

variable [CharZero K] [IsAlgClosed K]

namespace Children
variable (h : Children P d)
include h

omit [CharZero K] in
theorem power (hd : 0 < d) : ∃ f : K[X], f ≠ 0 ∧ f.natDegree = d ∧ border P = f^22 := by
  have hp : border P ≠ 0 := by
    intro e; have hh := h.degree; rw [e,natDegree_zero] at hh; omega
  obtain ⟨a,g,_,hg⟩ := pow_of_orders hp h.orders
  obtain ⟨c,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 22)
  rw [map_pow,← mul_pow] at hg
  have hh := h.degree
  rw [hg,natDegree_pow] at hh
  exact ⟨_,fun h => hp (by rw [hg,h]; simp),Nat.mul_left_cancel (by decide) hh,hg⟩

theorem error_degree (hd : 0 < d) (hu : q < 4) (he : P-S^22 = x K^q*U)
    (hn : border U ≠ 0) : 21*d ≤ (border U).natDegree := by
  obtain ⟨f,hf,hfd,hP⟩ := h.power hd
  by_cases hh : q = 0
  · subst q
    have hw := congrArg border he
    rw [map_sub,hP,map_pow,pow_zero,one_mul] at hw
    by_contra! hlt
    rw [← hw] at hlt
    exact hn (hw.symm.trans (sub_eq_zero.mpr
      (GD.power_unique (by decide : 0 < 22) hfd hd hlt)))
  have hh' : PowerRow 22 P q (border U) := ⟨by omega,hn,S,U,he,rfl⟩
  suffices hv : f^21 ∣ border U by
    have := natDegree_le_of_dvd hv hn
    rwa [natDegree_pow,hfd] at this
  apply GD.dvd_of_orders (pow_ne_zero _ hf)
  intro t
  rw [order_pow hf]
  by_cases ht : f.rootMultiplicity t = 0
  · simp [ht]
  have h₁ : (border P).rootMultiplicity t = 22*f.rootMultiplicity t := by rw [hP,order_pow hf]
  obtain ⟨l,e,δ,hl,he',hb⟩ := h.reach t _ (by omega) h₁
  have h₂ : e = f.rootMultiplicity t := by omega
  subst e
  have hs := moved_start (row_center_starts (hP.trans_ne (pow_ne_zero _ hf)) h₁) δ
  have ht' := ((hh'.at_center t).shift (by decide : 0 < 2) δ).initial_order (by decide)
    (by omega : 0 < f.rootMultiplicity t) hs (fourWidth hl hb) (by decide)
  rw [← rootMultiplicity_eq_natTrailingDegree] at ht'
  rcases ht' with h'|h'
  · exact h'
  rw [four hl,Nat.one_mul] at h'
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_mul_pos_right (by omega : 0 < l*f.rootMultiplicity t))
  rw [mul_left_comm,hl]
  omega

theorem aligned (hd : 0 < d) (he : ∀ i j : ℕ, i < 4 → 21*d ≤ j → entry (P-S^22) i j = 0) :
    x K^4 ∣ P-S^22 := by
  by_cases hh : P-S^22 = 0
  · rw [hh]; exact dvd_zero _
  obtain ⟨q,U,hq,hU⟩ := first_nonzero_row hh
  by_cases hu : 4 ≤ q
  · exact dvd_trans (pow_dvd_pow _ hu) ⟨_,hq⟩
  have hh := he q _ (by omega) (h.error_degree hd (by omega) hq hU)
  rw [hq,entry_row,coeff_natDegree] at hh
  exact (leadingCoeff_ne_zero.mpr hU hh).elim

theorem fit (hd : 0 < d) (hk : k*d = 4)
    (hU : Bound (inward (↑k) (↑(1:ℕ))) U (-((k:ℤ)*↑(22*d:ℕ))))
    (hS : Bound (inward (↑k) (↑(1:ℕ))) S (-((k:ℤ)*d)))
    (he : x K^8 ∣ U-S^22) (hp : P = focus k 1 (22*d) U) :
    x K^4 ∣ P-(focus k 1 d S)^22 := by
  apply h.aligned hd
  intro i j hi hj
  have hh := Nat.mul_le_mul_left k hj
  rw [mul_left_comm,hk] at hh
  have ht := (hU.sub (hS.inward_power 22)).focus_zero he (i := i) (j := j)
    (by rw [Nat.one_mul,four hk]; omega)
  rw [hp,← hS.focus_power,focus,focus,← map_sub]
  exact ht

end Children

end J2.Orbit363

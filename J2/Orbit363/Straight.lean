module

public import J2.Orbit363.Mirror

/-! # Residue bounds on the diagonal -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable [CharZero K]

theorem odd_order (hz : z ≠ 0) : (X^3+C a*X).rootMultiplicity z ≤ 1 := by
  have hn := X_add_C_ne_zero a
  have hh : (X+C a).comp (X^2) ≠ 0 := by
    intro h
    have he : ((X+C a).comp (X^2)).natDegree = 2 := by rw [natDegree_comp,natDegree_X_add_C,natDegree_X_pow,one_mul]
    simp [h] at he
  rw [show X^3+C a*X = X*(X+C a).comp (X^2) by simp [add_comp]; ring,
    rootMultiplicity_mul (mul_ne_zero X_ne_zero hh),
    rootMultiplicity_eq_zero (by simpa [IsRoot] using hz),zero_add,
    order_comp_pow hn hz (by decide)]
  exact (order_le_degree (X+C a) (z^2)).trans_eq (natDegree_X_add_C _)

theorem straight_kill (hw : DoubleTests.Width P 44)
    (hf : border P = (X^3+C a*X)^22) (hk : k ≤ 2) (hi : j+11+k/2 < i)
    (hp : WeightedPole P (y K^k*vertical (X^3+C a*X)^j) 44
      (↑((k+j*3+1)*1:ℕ)+(33:ℤ)-22-i) z m) : False := by
  let r := (X^3+C a*X).rootMultiplicity z
  have hd : (X^3+C a*X).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have hr : r ≤ 3 := (order_le_degree _ _).trans_eq hd
  have hn : X^3+C a*X ≠ 0 := by intro h; simp [h] at hd
  have hm := hp.order
  rw [hf,order_pow hn] at hm
  change 22*r = m at hm
  have hu : (y K-MvPolynomial.C z)^(r*j) ∣ vertical (X^3+C a*X)^j := by
    rw [pow_mul]
    apply pow_dvd_pow_of_dvd
    simpa only [r,map_pow,map_sub,vertical_X,vertical_C] using map_dvd (vertical (K := K)) (pow_rootMultiplicity_dvd (X^3+C a*X) z)
  apply hw.kill (by decide) hp
  by_cases hh : z = 0
  · have hv : (y K-MvPolynomial.C z)^k ∣ y K^k := by simp [hh]
    have ht := mul_dvd_mul hv hu
    rw [← pow_add] at ht
    refine dvd_trans (pow_dvd_pow _ ?_) ht
    subst m
    interval_cases r <;> omega
  refine dvd_trans (pow_dvd_pow _ ?_) (dvd_mul_of_dvd_right hu _)
  have hs : r ≤ 1 := odd_order hh
  subst m
  interval_cases r <;> omega

variable [IsAlgClosed K]

namespace Sheet
variable (h : Sheet P Q R f J)
include h

theorem straight_tests (hp : Level (dir 1 1) P 66) :
    ∃ a : K, Tests P Q 0 a 0 := by
  obtain ⟨a,ha⟩ := h.diagonal_odd hp
  obtain ⟨guide,o⟩ := h.outer_orders (by decide) (by decide) (by decide)
    (z := 0) (by rw [h.fixed]; decide) (by rw [h.fixed]; decide)
  obtain ⟨n,hn⟩ := top_exists (dir 1 1) (show Q ≠ 0 from
    fun hh => (h.monic.pow 3).ne_zero (by rw [← h.second,hh,map_zero]))
  have he := guide (by decide) (by decide) (top_of_mem hp o.vertex (by simp [wt_idx])) hn
  norm_num at he
  have hq : Level (dir 1 1) Q 99 := hn.bound.mono (by simp; omega)
  obtain ⟨S,t⟩ := Residue.table h.table.monic (by decide) (by decide : 0 < 1) hp hq
  refine ⟨a,?_⟩
  intro i j k hk hi
  obtain ⟨hl,hr⟩ := mirror_weights (d := 1) (straight a).1 k j
  refine DoubleTests.vanish t h.source (by decide) (by decide) (by decide) (by decide)
    (L := 44) (H := 66) rfl rfl hl ?_ 1024
  intro z m hv
  rw [hr,(straight a).2] at hv
  exact straight_kill (h.diagonal_width hp) ha hk hi hv

end Sheet

end J2.Orbit363

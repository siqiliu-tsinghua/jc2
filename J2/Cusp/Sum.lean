module

public import J2.Cusp.Singular

/-! # From critical discs to the common vertical divisor -/

@[expose] public section
noncomputable section
namespace J2.Cusp
open Polynomial Pivot

variable {K : Type*} [Field K] {P Q : Plane K} {p q f g A B G : K[X]}
  {m n i j k d b w : ℕ} {J z a c : K}
variable {L : Type*} [Field L] {h : Point K L} {u : L}

open scoped Classical

def Contact (p q : K[X]) : Prop :=
  ∀ (z : K) (k : ℕ), min (p.rootMultiplicity z) (q.rootMultiplicity z) = k →
    0 < k → ∃ c : K, (X-C z)^(2*k+1) ∣ q-C c*p ∨ (X-C z)^(2*k+1) ∣ p-C c*q

theorem order_common (hf : f ≠ 0) (hg : g ≠ 0) (z : K) :
    min (f.rootMultiplicity z) (g.rootMultiplicity z) =
      (gcd f g).rootMultiplicity z := by
  have hn : gcd f g ≠ 0 := fun he => hf (by
    have h := gcd_dvd_left f g
    rwa [he,zero_dvd_iff] at h)
  apply le_antisymm
  · exact (le_rootMultiplicity_iff hn).mpr (dvd_gcd
      ((le_rootMultiplicity_iff hf).mp (min_le_left _ _))
      ((le_rootMultiplicity_iff hg).mp (min_le_right _ _)))
  exact le_min ((le_rootMultiplicity_iff hf).mpr
    (dvd_trans (pow_rootMultiplicity_dvd (gcd f g) z) (gcd_dvd_left _ _)))
    ((le_rootMultiplicity_iff hg).mpr
      (dvd_trans (pow_rootMultiplicity_dvd (gcd f g) z) (gcd_dvd_right _ _)))

variable [IsAlgClosed L] [CharZero K] [IsAlgClosed K]

theorem loss (h : Point K L) (hp : Point.base P ≠ 0) (hq : Point.base Q ≠ 0)
    (he : jac P Q = MvPolynomial.C J*x K^d) (hj : J ≠ 0) (hd : 4 ≤ d)
    (hn : ¬ Contact (Point.base P) (Point.base Q)) :
    h.r^(d*(gcd (Point.base P) (Point.base Q)).natDegree-2) ≤ h.total 1 P Q := by
  unfold Contact at hn
  push Not at hn
  obtain ⟨z,k,ho,hk,hb⟩ := hn
  let r (a : K) := min ((Point.base P).rootMultiplicity a) ((Point.base Q).rootMultiplicity a)
  have hh : h.r^(d*k-2) ≤ h.single 1 P Q z := by
    rcases le_total ((Point.base P).rootMultiplicity z) ((Point.base Q).rootMultiplicity z)
      with h₁ | h₁
    · rw [min_eq_left h₁] at ho
      refine singular h hp ho hk ?_ he hj (by omega)
      intro hw
      obtain ⟨c,hc⟩ := contact hd hw hp ho hk hj he
      exact (hb c).1 hc
    rw [min_eq_right h₁] at ho
    have he' : jac Q P = MvPolynomial.C (-J)*x K^d := by
      rw [jac_swap,he,map_neg,neg_mul]
    rw [Point.single,Point.piece,Point.weight_swap (h.line_lift _ (by decide))
      (h.line_lift _ (by decide)) hp hq]
    refine singular h hq ho hk ?_ he' (neg_ne_zero.mpr hj) (by omega)
    intro hw
    obtain ⟨c,hc⟩ := contact hd hw hq ho hk (neg_ne_zero.mpr hj) he'
    exact (hb c).2 hc
  let M (a : K) := d*r a - if a = z then 2 else 0
  let S := (Point.base P).roots.toFinset
  have hz : z ∈ S := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr
    ((rootMultiplicity_pos hp).mp (by omega)))
  have h₀ : ∑ a ∈ S, r a ≤ (gcd (Point.base P) (Point.base Q)).natDegree := by
    simp only [r,order_common hp hq]
    exact Point.sum_bound _ _
  have h₁ : (∑ a ∈ S, M a)+2 = d*∑ a ∈ S, r a := by
    rw [← show (∑ a ∈ S, (if a = z then 2 else 0)) = (2:ℕ) from by simp [hz],
      ← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hz : a = z
    · subst a
      simp only [M,r,ho,ite_true]
      exact Nat.sub_add_cancel ((by omega : 2 ≤ d).trans (Nat.le_mul_of_pos_right d hk))
    simp [M,hz]
  refine le_trans ?_ (h.pieces_lower 1 P Q S M ?_)
  · apply (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mpr
    have := Nat.mul_le_mul_left d h₀
    omega
  intro a _
  by_cases ha : a = z
  · subst a
    simpa only [M,r,ho,ite_true] using hh
  simp only [M,ite_eq_right ha,Nat.sub_zero]
  exact Point.lower_two (h.line_lift _ (by decide : 0 < 1)) (h.line_lift _ (by decide : 0 < 1))
    hp hq (by simpa using h.separate_jac (by decide : 0 < 1) he hj) a

theorem cap (h : Point K L) (hp : Point.base P ≠ 0) (hq : Point.base Q ≠ 0)
    (he : jac P Q = MvPolynomial.C J*x K^d) (hj : J ≠ 0) (hd : 4 ≤ d)
    (hb : (gcd (Point.base P) (Point.base Q)).natDegree ≤ b)
    (hn : (gcd (Point.base P) (Point.base Q)).natDegree = b →
      ¬ Contact (Point.base P) (Point.base Q)) :
    h.AtMost (d*b-2) (h.total 1 P Q) := by
  unfold Point.AtMost
  rcases hb.eq_or_lt with h₁|h₁
  · rw [← h₁]
    exact loss h hp hq he hj hd (hn h₁)
  have ht := Point.lower (h.line_lift P (by decide : 0 < 1))
    (h.line_lift Q (by decide : 0 < 1)) hp hq (h.separate_jac (by decide) he hj)
    (d := gcd (Point.base P) (Point.base Q)) (fun a => (order_common hp hq a).le)
  rw [one_mul] at ht
  refine le_trans ?_ ht
  apply (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mpr
  have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt h₁)
  rw [Nat.mul_succ] at this
  omega

end J2.Cusp

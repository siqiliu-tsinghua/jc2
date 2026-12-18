module

public import J2.Orbit360.AngleRoot
public import J2.Good.Horner

/-! # Integrality at the terminal angle -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F f D : K[X]}
    {J γ δ ρ η a b c s z : K} {u : Finset K} {v : K → K}
    {i j k l m n p q r : ℕ}
open ClockReduction
open scoped Classical

open Good IsLocalRing
variable {O : ValuationSubring K} {α β : K}

theorem nz19 [CharP K 19] (n : ℕ) [n.AtLeastTwo] (h : ¬ 19 ∣ n) : (OfNat.ofNat n:K) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff K 19]
  exact h

theorem reduce_angle (O : ValuationSubring K) [CharP (ResidueField O) 19] (hz : angle z = 0) :
    ∃ t, Red O z t ∧ angle t = 0 := by
  have hr : Check.Horner.val z [8,16,15,4,2] = 0 := by
    norm_num [Check.Horner.val]
    unfold angle at hz
    linear_combination hz
  obtain ⟨t,ht,he⟩ := Check.Horner.reduce_root (A := O) hr
    (by norm_num [Check.Horner.val]; exact nz19 2 (by decide))
  refine ⟨t,ht,?_⟩
  norm_num [Check.Horner.val] at he
  unfold angle
  linear_combination he

variable [CharP (ResidueField O) 19]

theorem mem_div (h : a ∈ O) (n : ℕ) [n.AtLeastTwo] (hn : ¬ 19 ∣ n) : a/OfNat.ofNat n ∈ O := by
  rw [div_eq_mul_inv]
  exact mul_mem h ((Red.ofNat O n).inv (nz19 _ hn)).mem

theorem Lead.params (h : Lead E G J z α β) (O : ValuationSubring K)
    [CharP (ResidueField O) 19] : z ∈ O ∧ α ∈ O ∧ β ∈ O := by
  obtain ⟨t,ht,he⟩ := reduce_angle O h.root
  have hn : t ≠ 0 := by
    intro hh
    rw [hh] at he
    norm_num [angle] at he
    exact nz19 8 (by decide) he
  have hm : t+1 ≠ 0 := by
    intro hh
    rw [eq_neg_of_add_eq_zero_left hh] at he
    norm_num [angle] at he
    exact nz19 5 (by decide) he
  exact ⟨ht.mem,((ht.sub (Red.one _)).divide ht hn α h.simple).mem,
    ((Red.ofNat O 9).neg.divide ((Red.ofNat O 2).mul (ht.add (Red.one _)))
      (mul_ne_zero (nz19 2 (by decide)) hm) β h.pair).mem⟩

set_option maxHeartbeats 800000 in
theorem Lead.mem (h : Lead E G J z α β) (h₁ : entry E 0 0 = 1) (h₂ : entry G 0 0 = 1)
    (hl : ∀ k, 12+0 < 3*k → entry E 0 k = 0)
    (hr : ∀ k, 16+0 < 3*k → entry G 0 k = 0)
    (O : ValuationSubring K) [CharP (ResidueField O) 19] :
    (∀ k, entry E 0 k ∈ O) ∧ (∀ k, entry G 0 k ∈ O) ∧ J ∈ O := by
  obtain ⟨hz,hα,hβ⟩ := h.params O
  have hp : ∀ k, entry E 0 k ∈ O := by
    intro k
    by_cases hk : 4 < k
    · rw [hl _ (by omega)]; exact O.zero_mem
    interval_cases k <;> simp only [h₁,h.e1,h.e2,h.e3,h.e4] <;>
      repeat' first
      | exact hz | exact hα | exact hβ | exact O.one_mem
      | apply add_mem | apply mul_mem | apply pow_mem
      | apply mem_div _ 9 (by decide) | exact (Red.ofNat O _).mem
  have hq : ∀ k, entry G 0 k ∈ O := by
    intro k
    by_cases hk : 5 < k
    · rw [hr _ (by omega)]; exact O.zero_mem
    interval_cases k <;> simp only [h₂,h.g1,h.g2,h.g3,h.g4,h.g5] <;>
      repeat' first
      | exact hp _ | exact hα | exact hβ | exact O.one_mem
      | apply add_mem | apply mul_mem | apply pow_mem
      | apply mem_div _ 9 (by decide) | apply mem_div _ 3 (by decide)
      | exact (Red.ofNat O _).mem
  refine ⟨hp,hq,?_⟩
  rw [h.last]
  exact mul_mem (mul_mem (Red.ofNat O 2).mem (hp _)) (hq _)

end J2.Orbit360

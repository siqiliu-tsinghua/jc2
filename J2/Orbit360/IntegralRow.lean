module

public import J2.Orbit360.IntegralAngle
public import J2.Orbit360.Wiring

/-! # The row of radial degree zero is integral -/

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

theorem head_mul (hl : ∀ k, entry E 0 k ∈ O) (hr : ∀ k, entry G 0 k ∈ O)
    (k : ℕ) : entry (E*G) 0 k ∈ O := by
  rw [entry_mul,Finset.sum_range_one]
  exact sum_mem fun i _ => mul_mem (hl _) (hr _)

theorem head_square (hl : entry E 0 0 = 1) : entry (E^2) 0 0 = 1 := by
  rw [sq,entry_mul,Finset.sum_range_one,Finset.sum_range_one,Nat.sub_zero,hl,mul_one]

theorem Ratio.head_mem (h : Ratio E G U r m) (hu : entry E 0 0 = 1)
    (hl : ∀ k, entry E 0 k ∈ O) (hr : ∀ k, entry G 0 k ∈ O) :
    ∀ k ≤ m, entry U 0 k ∈ O := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hb := h 0 (Nat.zero_le _) k hk
    rw [entry_mul,Finset.sum_range_one,Finset.sum_range_succ',hu,Nat.sub_zero,
      Nat.sub_zero,one_mul,add_comm,← eq_sub_iff_add_eq] at hb
    rw [hb]
    refine sub_mem (hr _) (sum_mem fun i hi => mul_mem (hl _) (ih _ ?_ (by omega)))
    have := Finset.mem_range.mp hi
    omega

theorem Profile.zeros (h : Profile E G U L A J F D) (hf : F.coeff 0 = 1) :
    entry E 0 0 = 1 ∧ entry G 0 0 = 1 := by
  rw [h.firstColumn,h.secondColumn]
  simp only [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero F,hf,one_pow,and_self]

theorem Profile.delta_none [CharZero K] (h : Profile E G U L A J F D) (hf : F.coeff 0 = 1)
    (O : ValuationSubring K) [CharP (ResidueField O) 19]
    (hv : entry E 0 1 ∈ O) : D.coeff 0 ∈ O := by
  have he := h.variation 0
  rw [Board.mean_coeff,Finset.sum_range_one,← h.firstColumn,(h.zeros hf).1] at he
  obtain ⟨b,hb⟩ := Red.exists_of_mem hv
  exact (hb.neg.divide (Red.ofNat O 30) (nz19 30 (by decide)) _ (by
    norm_num at he
    linear_combination he)).mem

open Board
set_option maxHeartbeats 550000 in
theorem Profile.head [CharZero K] (h : Profile E G U L A J F D) (hf : F.coeff 0 = 1)
    (hl : Lead E G J z α β)
    (O : ValuationSubring K) [CharP (ResidueField O) 19] :
    ∀ t < 50, data E G U L A F D J z α β t ∈ O := by
  obtain ⟨hp,hq⟩ := h.zeros hf
  obtain ⟨hz,hα,hβ⟩ := hl.params O
  obtain ⟨he,hg,hj⟩ := hl.mem hp hq (h.left 0) (h.right 0) O
  have he' (k) : entry (E^2) 0 k ∈ O := by rw [sq]; exact head_mul he he _
  have hg' (k) : entry (G^2) 0 k ∈ O := by rw [sq]; exact head_mul hg hg _
  have hu := h.first.head_mem hp he hg
  have hw := h.square.head_mem (head_square hp) he' hg'
  have ha := h.inverse.head_mem hq hg he'
  have hf' : (F^2).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hf,one_pow]
  intro t ht
  rw [data,ite_eq_right (by omega),Nat.div_eq_of_lt ht,Nat.mod_eq_of_lt ht]
  split_ifs
  · exact hα
  · exact hβ
  · exact hz
  · exact hj
  rw [Board.row]
  split_ifs
  · exact he _
  · exact hg _
  · exact hu _ (by omega)
  · exact hw _ (by omega)
  · exact ha _ (by omega)
  · exact he' _
  · exact hg' _
  · rw [hf]; exact O.one_mem
  · rw [hf']; exact O.one_mem
  · exact h.delta_none hf O (he _)
  exact O.zero_mem

end J2.Orbit360

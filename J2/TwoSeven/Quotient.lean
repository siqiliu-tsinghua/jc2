module

public import J2.TwoSeven.Window
public import J2.OneSixtyEight.Nonzero
public import J2.OneTwentySix.Edge

/-! # Reusing the sevenfold quotient rows on the leading face

Only the first eight terms of the quotient are needed. They exist
formally because the first coefficient of the denominator is one.
-/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Check OneSixtyEight.Seven

variable {K : Type*} [Field K] {σ : ℕ → K} {p q z : ℕ → K} {s : K}

def division (p q : ℕ → K) (n : ℕ) : K :=
  q n - ∑ i ∈ Finset.range n, if i < n then p (i+1)*division p q (n-(i+1)) else 0
termination_by n
decreasing_by omega

def IsDivision (p q z : ℕ → K) : Prop :=
  ∀ n, ∑ i ∈ Finset.range (n+1), p i*z (n-i) = q n

theorem divide (hp : p 0 = 1) (q : ℕ → K) : IsDivision p q (division p q) := by
  intro n
  rw [Finset.sum_range_succ',hp,one_mul,Nat.sub_zero,division.eq_1 p q n]
  suffices (∑ i ∈ Finset.range n, if i < n then p (i+1)*division p q (n-(i+1)) else 0) =
      ∑ i ∈ Finset.range n, p (i+1)*division p q (n-(i+1)) by rw [this]; ring
  exact Finset.sum_congr rfl fun _ hi => ite_eq_left (Finset.mem_range.mp hi)

def stretch (s : K) (p : ℕ → K) (i : ℕ) := s^i*p i

theorem IsDivision.stretch (h : IsDivision p q z) (s : K) :
    IsDivision (TwoSeven.stretch s p) (TwoSeven.stretch s q) (TwoSeven.stretch s z) := by
  intro n
  unfold TwoSeven.stretch
  rw [← h n,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : i+(n-i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [mul_mul_mul_comm,← pow_add,he]

def values (p q z : ℕ → K) (i : ℕ) :=
  if i < 16 then p i else if i < 32 then q (i-16) else z (i-32)

def vectorAt (p q z : ℕ → K) (i : ℕ) := values p q z (decode i)

theorem read_p (p q z : ℕ → K) {i : ℕ} (hi : i ≤ 7) :
    value (vectorAt p q z) (label i) = p i := by
  unfold vectorAt
  rw [value_label _ (by omega),values,ite_eq_left (by omega)]

theorem read_q (p q z : ℕ → K) {i : ℕ} (hi : i ≤ 10) :
    value (vectorAt p q z) (label (16+i)) = q i := by
  unfold vectorAt
  rw [value_label _ (by omega),values,ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem read_z (p q z : ℕ → K) {i : ℕ} (hi : i ≤ 7) :
    value (vectorAt p q z) (label (32+i)) = z i := by
  unfold vectorAt
  rw [value_label _ (by omega),values,ite_eq_right (by omega),ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

theorem IsDivision.row (h : IsDivision p q z) {i j : ℕ} (hi : i < 8) (he : 2*i+j = 28) :
    rowValue (vectorAt p q z) (pairRow (qt i (j-7)) (1,1) 1 ++ convolution pt zt (-1) i j) = 0 := by
  let σ := vectorAt p q z
  have hadd (p q : Row) : rowValue σ (p++q) = rowValue σ p+rowValue σ q := by simp [rowValue]
  have hq : qt i (j-7) = (label (16+i),1) := ite_eq_left (by omega)
  rw [hadd,hq,row_pair]
  have hc : rowValue σ (convolution pt zt (-1) i j) = -q i := by
    rw [← h i,← Finset.sum_neg_distrib]
    simp only [convolution,row_range,row_pair]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hi' := Finset.mem_range.mp hk
    rw [Finset.sum_eq_single_of_mem (14-2*k) (Finset.mem_range.mpr (by omega))]
    · have hp : pt k (14-2*k) = (label k,1) := by
        unfold pt slots; rw [ite_eq_left (by omega),Nat.zero_add]
      have hz : zt (i-k) (j-(14-2*k)) = (label (32+(i-k)),1) := ite_eq_left (by omega)
      rw [hp,hz,read_p _ _ _ (by omega),read_z _ _ _ (by omega)]
      simp
    · intro l _ hl
      have hp : pt k l = (0,0) := ite_eq_right (by omega)
      simp [hp]
  rw [hc,read_q _ _ _ (by omega),value_one]
  simp

end J2.TwoSeven

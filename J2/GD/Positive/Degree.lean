module

public import J2.GD.Positive.Rigid
public import J2.GD.Positive.Excess

/-! # The coefficient-degree inequality on a list of orbit orders -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.GD
open Opposite

variable {K : Type*} [Field K] {m n p j e i : ℕ} {l : List ℕ}
  {f S L κ : Polynomial K} {c : K}

theorem common_dvd (n : ℕ) (l : List ℕ) : common n l ∣ n := by
  induction l with
  | nil => exact dvd_refl _
  | cons i l ih => exact (Nat.gcd_dvd_right i _).trans ih

theorem common_pos (hn : 0 < n) (l : List ℕ) : 0 < common n l :=
  Nat.pos_of_ne_zero fun hz => hn.ne' (zero_dvd_iff.mp (hz ▸ common_dvd n l))

theorem common_mem (n : ℕ) (hi : i ∈ l) : common n l ∣ i := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    rcases List.mem_cons.mp hi with rfl|ht
    · exact Nat.gcd_dvd_left _ _
    exact (Nat.gcd_dvd_right _ _).trans (ih ht)

def excess (m n : ℕ) (l : List ℕ) := (l.map fun i => m*i-n).sum

def coeffDegree (m n p e j : ℕ) (l : List ℕ) : Bool :=
  decide (common n (m*e :: l.map (m*·))*(p*j) ≤ m*e-n+p*excess m n l)

theorem order_dvd (hf : f ≠ 0) (z : K) :
    common n ((masses f).map (m*·)) ∣ m*f.rootMultiplicity z := by
  by_cases hz : 0 < f.rootMultiplicity z
  · exact common_mem _ (List.mem_map_of_mem
      ((masses_mem f).mpr ⟨z,(root_mem hf).mpr hz,rfl⟩))
  rw [Nat.eq_zero_of_not_pos hz,mul_zero]
  exact dvd_zero _

variable [CharZero K] [IsAlgClosed K]

theorem Positions.high (h : Positions m n p j e f L κ) (hs : Clock m n f S c) :
    S.natDegree = 1+p*j := by
  have ho := h.orbits
  have hp := h.symm
  have hl := h.degree
  have hi := Nat.mul_lt_mul_of_pos_right hp hl
  rw [one_mul] at hi
  have hd : 0 < (unitLeading f).natDegree := by rw [ho.total]; omega
  have ht := unit_clock hs
  have hh : 1 < S.natDegree := by
    by_contra! hle
    obtain ⟨a,ha⟩ := ht.linear_root hd hle
    rw [ho.total] at ha
    by_cases hz : a = 0
    · rw [hz,ho.order_zero] at ha; omega
    rw [ho.order hz] at ha
    have := order_le_degree L (a^p)
    omega
  exact Nat.mul_left_cancel hs.den ((ht.degree hd hh).symm.trans (Part.ratio h.part))

theorem Positions.coeffDegree (h : Positions m n p j e f L κ) (hs : Clock m n f S c) :
    GD.coeffDegree m n p e j (masses L) = true := by
  have ho := h.orbits
  have hn := hs.den
  have hd : 0 < (unitLeading f).natDegree := by
    rw [ho.total]; exact Nat.add_pos_right _ (Nat.mul_pos ho.pp h.degree)
  have hc := (unit_clock hs).excess hd
    (common_pos hn (m*e :: (masses L).map (m*·))) (common_dvd _ _) (by
      intro z
      by_cases hz : z = 0
      · rw [hz,ho.order_zero]; exact Nat.gcd_dvd_left _ _
      rw [ho.order hz]
      exact (Nat.gcd_dvd_right _ _).trans (order_dvd ho.ne _))
  rw [ho.sum (fun i => m*i-n) (by simp),ho.order_zero,h.high hs,
    Nat.add_sub_cancel_left,← masses_sum L (fun i => m*i-n)] at hc
  exact decide_eq_true hc

end J2.GD

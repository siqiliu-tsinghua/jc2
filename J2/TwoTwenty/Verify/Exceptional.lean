module

public import J2.TwoTwenty.Verify.Coordinates
public import J2.TwoTwenty.Tangent

/-! # Six independent labels for the direction of the first variation -/

@[expose] public section
namespace J2.TwoTwenty.Verify
open Check.Packed Polynomial

def labels := [19,23,29,31,37,41]
def mark (j : ℕ) := labels[j]?.getD 0

def varied (i : ℕ) : Expr :=
  accumulate (fun j => integer (choose 25 (i-(j+2))) (variableAt (mark j))) 6

def exceptional := equations (coeff 25 0) varied 8

variable {E : Type*} [Field E] {q : Polynomial E}

def suffix (p : Coords E) (q : Polynomial E) : ℕ → E
  | 19 => p.l*q.coeff 2
  | 23 => p.l*q.coeff 3
  | 29 => p.l*q.coeff 4
  | 31 => p.l*q.coeff 5
  | 37 => p.l*q.coeff 6
  | 41 => p.l*q.coeff 7
  | _ => 0

theorem mark_value (p : Coords E) (q : Polynomial E) (j : ℕ) (hj : j < 6) :
    Check.value (assign p 0 (suffix p q)) (mark j) = p.l*q.coeff (j+2) := by
  rw [Check.value_prime _ (show Nat.Prime (mark j) by interval_cases j <;> decide)]
  interval_cases j <;> rfl

theorem varied_sum (h : Direction q) (i : ℕ) (hi : 23 ≤ i) :
    ((1+X)^25*q).coeff i = ∑ j ∈ Finset.range 6,
      q.coeff (j+2)*(Nat.choose 25 (i-(j+2)):E) := by
  rw [mul_comm,mul_row,← Finset.sum_subset (Finset.range_mono (by omega : 8 ≤ i+1))]
  · rw [show 8 = 6+1+1 by rfl,Finset.sum_range_succ',Finset.sum_range_succ',
      X_pow_dvd_iff.mp h.start _ (by decide : 0 < 2),
      X_pow_dvd_iff.mp h.start _ (by decide : 1 < 2)]
    simp only [zero_mul,add_zero,coeff_one_add_X_pow]
  intro j _ hj
  rw [Finset.mem_range] at hj
  rw [coeff_eq_zero_of_natDegree_lt (by have := h.small; omega : q.natDegree < j),zero_mul]

variable [CharP E 31]

theorem varied_ok (h : Direction q) (p : Coords E) (i : ℕ) (hi : 23 ≤ i) :
    Represents (assign p 0 (suffix p q)) (varied i) (p.l*((1+X)^25*q).coeff i) := by
  rw [varied_sum h i hi,Finset.mul_sum]
  refine Represents.sum fun j hj => ?_
  have he := (Represents.atom (assign p 0 (suffix p q)) (mark j)).int (choose 25 (i-(j+2)))
  rw [mark_value p q j hj,choose_eq,Int.cast_natCast,mul_comm,mul_assoc] at he
  rw [show choose 25 (i-(j+2)) = _ from choose_eq ..]
  exact he

theorem exceptional_relations {p : Coords E} (h : Direction q)
    (hs : System 5 20 ((1+X:Polynomial E)^25).coeff ((1+X)^25*q).coeff p) :
    Relations (assign p 0 (suffix p q)) 2 exceptional := by
  have hk (i : ℕ) : Represents (assign p 0 (suffix p q)) (coeff 25 0 i)
      (((1+X:Polynomial E)^25).coeff i) := by
    simpa [family,Good.linear] using assigned_coeff p 0 (suffix p q) 25 0 i
  exact (assigned hk (fun i hi _ => varied_ok h p i hi)).relations hs le_rfl

theorem exceptional_ok {c : Proof}
    (hc : clears exceptional 3 (lit 1) (7::11::13::17::labels) c = true)
    (h : Direction q) (hw : Possible ((1+X:Polynomial E)^25).coeff ((1+X)^25*q).coeff) :
    False := by
  obtain ⟨p,hp,hs⟩ := hw
  obtain ⟨hn,hz⟩ := tail_only hp hs.square (exceptional_relations h hs)
    (word_one _) one_ne_zero hc
  apply h.nz
  ext i
  rw [coeff_zero]
  by_cases hi : i < 2
  · exact X_pow_dvd_iff.mp h.start _ hi
  by_cases hj : 7 < i
  · exact coeff_eq_zero_of_natDegree_lt (h.small.trans_lt hj)
  have hk : i-2 < 6 := by omega
  have hm := hz (mark (i-2)) (by interval_cases i <;> decide)
  rw [mark_value _ _ _ hk,Nat.sub_add_cancel (by omega)] at hm
  exact (mul_eq_zero.mp hm).resolve_left hn

end J2.TwoTwenty.Verify

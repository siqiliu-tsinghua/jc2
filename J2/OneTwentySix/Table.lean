module

public import J2.Check.Labels
public import J2.OneTwentySix.Trim

/-! # Coefficient slots for the fivefold chart

The two tables encode 12P and 27Q. Unknown slots carry the unscaled
coefficients. Thus the whole bracket is multiplied by 324.
-/

@[expose] public section
namespace J2.OneTwentySix
open Check MvPolynomial

def first : Check.Table := fun i j =>
  if 28 < i+2*j ∨ 4+2*j < 3*i then (1,0)
  else if i+2*j = 28 then (1,if 10 ≤ j then (4:ℕ).choose (j-10) else 0)
  else if i = 2 ∧ j = 1 then (1,12)
  else if i = 4 ∧ j = 4 then (1,15)
  else if i = 6 ∧ j = 7 then (1,6)
  else (label (22*i+j),12)

def second : Check.Table := fun i j =>
  if 42 < i+2*j ∨ 6+2*j < 3*i then (1,0)
  else if i+2*j = 42 then (1,if 15 ≤ j then 2*((6:ℕ).choose (j-15):ℤ) else 0)
  else if i = 2 ∧ j = 0 then (1,27)
  else if i = 4 ∧ j = 3 then (1,135)
  else if i = 6 ∧ j = 6 then (1,144)
  else if i = 8 ∧ j = 9 then (1,72)
  else if i = 10 ∧ j = 12 then (1,18)
  else if i = 8 ∧ j = 10 then (1,0)
  else (label (22*(9+i)+j),27)

def equations : Check.System := away first second 3 0

noncomputable section
variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}

def slots (P Q : Plane K) (n : ℕ) :=
  if n < 198 then entry P (n/22) (n%22) else entry Q (n/22-9) (n%22)

theorem Fixed.first (h : Fixed P Q) :
    Represents (fun n => slots P Q (decode n)) OneTwentySix.first (C 12*P) := by
  intro i j
  rw [entry_scale]
  unfold OneTwentySix.first
  split
  · rename_i he
    simp [h.fst.toRegion.vanish he]
  split
  · rename_i he
    rw [h.fst.edge i j he]
    norm_num [value_one]
    split <;> ring
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.p₀]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.p₁]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.p₂]
  simp only [value_label (slots P Q) (by omega : 22*i+j < 512)]
  simp only [slots,
    ite_eq_left (by omega : 22*i+j < 198),show (22*i+j)/22 = i by omega,
    show (22*i+j)%22 = j by omega]
  norm_num

theorem Fixed.second (h : Fixed P Q) :
    Represents (fun n => slots P Q (decode n)) OneTwentySix.second (C 27*Q) := by
  intro i j
  rw [entry_scale]
  unfold OneTwentySix.second
  split
  · rename_i he
    simp [h.snd.toRegion.vanish he]
  split
  · rename_i he
    rw [h.snd.edge i j he]
    norm_num [value_one]
    split <;> ring
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.q₀]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.q₁]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.q₂]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.q₃]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.q₄]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [h.q₅]
  simp only [value_label (slots P Q) (by omega : 22*(9+i)+j < 512)]
  simp only [slots,
    ite_eq_right (by omega : ¬22*(9+i)+j < 198),
    show (22*(9+i)+j)/22-9 = i by omega,show (22*(9+i)+j)%22 = j by omega]
  norm_num

theorem Fixed.solution (h : Fixed P Q) :
    Solution (fun n => slots P Q (decode n)) equations := by
  apply Check.solution (J := 12*27*(-2)) h.first h.second
  rw [jac_C_mul_left,jac_C_mul_right,h.jacobian,pow_zero,mul_one,map_mul,map_mul]
  ring

end
end J2.OneTwentySix

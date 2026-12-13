module

public import J2.OneFortyFour.Trim
public import J2.Check.Labels

/-! # The exact four layers for the fractional split, with denominators cleared -/

@[expose] public section
namespace J2.OneFortyFour
open Check MvPolynomial

def first : Check.Table := fun i j =>
  if 2 < i ∨ 4+i < j then (1,0)
  else if i = 0 ∧ j = 0 then (1,0)
  else if i = 0 ∧ j = 1 then (1,2)
  else if i = 0 ∧ j = 2 then (1,15)
  else if i = 0 ∧ j = 3 then (1,36)
  else if i = 0 ∧ j = 4 then (1,36)
  else if i = 1 ∧ j = 5 then (1,72)
  else if i = 2 ∧ j = 6 then (1,36)
  else (label (10*i+j),36)

def second : Check.Table := fun i j =>
  if 3 < i ∨ 6+i < j then (1,0)
  else if i = 0 ∧ j = 0 then (1,0)
  else if i = 0 ∧ j = 1 then (1,1)
  else if i = 0 ∧ j = 2 then (1,30)
  else if i = 0 ∧ j = 3 then (1,192)
  else if i = 0 ∧ j = 4 then (1,576)
  else if i = 0 ∧ j = 5 then (1,864)
  else if i = 0 ∧ j = 6 then (1,576)
  else if i = 1 ∧ j = 4 then (1,0)
  else if i = 1 ∧ j = 7 then (1,1728)
  else if i = 2 ∧ j = 8 then (1,1728)
  else if i = 3 ∧ j = 9 then (1,576)
  else (label (10*(3+i)+j),576)

def equations : Check.System := linearSource 2 3 first second

noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K}

def slots (P Q : Plane K) (n : ℕ) :=
  if n < 30 then entry P (n/10) (n%10) else entry Q (n/10-3) (n%10)

theorem Trim.first (h : Trim P Q) :
    Represents (fun n => slots P Q (decode n)) OneFortyFour.first (C 36*P) := by
  intro i j
  rw [entry_scale]
  unfold OneFortyFour.first
  split
  · rename_i he
    simp [h.fst.vanish he]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.fst.zero]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one]
    linear_combination -2*h.p₁
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one]
    linear_combination -3*h.p₂
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.p₃]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.p₄]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.u₁]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.u₂]
  simp only [value_label (slots P Q) (by omega : 10*i+j < 512)]
  simp only [slots,ite_eq_left (by omega : 10*i+j < 30),
    show (10*i+j)/10 = i by omega,show (10*i+j)%10 = j by omega]
  norm_num

set_option maxHeartbeats 750000 in
theorem Trim.second (h : Trim P Q) :
    Represents (fun n => slots P Q (decode n)) OneFortyFour.second (C 576*Q) := by
  intro i j
  rw [entry_scale]
  unfold OneFortyFour.second
  by_cases ha : 3 < i ∨ 6+i < j
  · rw [ite_eq_left ha]
    simp [h.snd.vanish ha]
  rw [ite_eq_right ha]
  by_cases hb : i = 0 ∧ j = 0
  · rw [ite_eq_left hb]
    obtain ⟨rfl,rfl⟩ := hb
    norm_num [value_one,h.snd.zero]
  rw [ite_eq_right hb]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one]
    linear_combination -1*h.q₁
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one]
    linear_combination -6*h.q₂
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one]
    linear_combination -192*h.q₃
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.q₄]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one]
    linear_combination -288*h.q₅
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.q₆]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.free]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.v₁]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.v₂]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    norm_num [value_one,h.v₃]
  simp only [value_label (slots P Q) (by omega : 10*(3+i)+j < 512)]
  simp only [slots,ite_eq_right (by omega : ¬ 10*(3+i)+j < 30),
    show (10*(3+i)+j)/10-3 = i by omega,show (10*(3+i)+j)%10 = j by omega]
  norm_num

theorem Trim.solution (h : Trim P Q) : Solution (fun n => slots P Q (decode n)) equations := by
  apply linear_solution h.first h.second
  intro i j hj hi
  rw [localJac_scale,mul_left_comm,entry_scale,h.source i j hj hi,mul_zero]

end
end J2.OneFortyFour

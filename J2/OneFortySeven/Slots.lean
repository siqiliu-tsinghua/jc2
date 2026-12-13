module

public import J2.OneFortySeven.Trim
public import J2.Check.Labels
public import J2.Check.Local

/-! # Polynomial coefficients and the six auxiliary scalar slots -/

@[expose] public section
namespace J2.OneFortySeven
open Check

def slot (e i j : ℕ) := label ((if e = 7 then 440 else 10) + 43*i+j)

def grid (r e : ℕ) : Check.Table := fun i j =>
  if i ≤ 3*e ∧ i+j ≤ 6*e ∧ 20*e ≤ 7*i+(7-r)*j then (slot e i j,1) else (1,0)

def aux (i : ℕ) : Term := (label i,1)

def quad (i : ℕ) : Term := if i ≤ 2 then aux (3+i) else (1,0)

noncomputable section
variable {K : Type*} [Field K] {P Q T : Plane K} {U : Polynomial K} {J d g : K}
  {r e : ℕ}

def data (P Q : Plane K) (U : Polynomial K) (J d g : K) (i : ℕ) : K :=
  if i = 0 then d else if i = 1 then g else if i = 2 then J else
  if i < 10 then U.coeff (i-3) else
  if i < 440 then entry P ((i-10)/43) ((i-10)%43)
  else entry Q ((i-440)/43) ((i-440)%43)

def assignment (P Q : Plane K) (U : Polynomial K) (J d g : K) :=
  fun x => data P Q U J d g (decode x)

theorem aux_val {i : ℕ} (hi : i < 1536) :
    value (assignment P Q U J d g) (label i) = data P Q U J d g i :=
  value_wide _ hi

theorem aux_d : value (assignment P Q U J d g) (label 0) = d :=
  value_wide _ (by decide)

theorem aux_g : value (assignment P Q U J d g) (label 1) = g :=
  value_wide _ (by decide)

theorem aux_j : value (assignment P Q U J d g) (label 2) = J :=
  value_wide _ (by decide)

theorem aux_quad (hu : U.natDegree ≤ 2) (i : ℕ) :
    ((quad i).2:K)*value (assignment P Q U J d g) (quad i).1 = U.coeff i := by
  unfold quad
  split
  · rename_i hi
    simp only [aux,aux_val (by omega : 3+i < 1536)]
    simp [data,show 3+i < 10 by omega,show 3+i ≠ 1 by omega,show 3+i ≠ 2 by omega]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree < i)]

theorem Region.outside (hp : Region r e T) (hw : Rim (e*3) T d) (i j : ℕ)
    (hi : ¬ (i ≤ 3*e ∧ i+j ≤ 6*e ∧ 20*e ≤ 7*i+(7-r)*j)) : entry T i j = 0 := by
  by_contra hn
  have hm := MvPolynomial.mem_support_iff.mpr hn
  have h₁ := hw.width _ hm
  have h₂ := hp.upper _ hm
  have h₃ := hp.lower _ hm
  rw [wt_axis,idx_left] at h₁
  rw [wt_dir,idx_left,idx_right] at h₂
  rw [wt_inward,idx_left,idx_right,← Nat.cast_mul (7-r)] at h₃
  omega

theorem BoundedFrame.first_grid {f : Polynomial K} (h : BoundedFrame r P Q f J d)
    (U : Polynomial K) (g : K) : Represents (assignment P Q U J d g) (grid r r) P := by
  intro i j
  have := h.which
  unfold grid
  split
  · rename_i hi
    simp only [slot,ite_eq_right (by omega : r ≠ 7),
      aux_val (by omega : 10+43*i+j < 1536)]
    simp only [data,ite_eq_right (by omega : 10+43*i+j ≠ 0),ite_eq_right (by omega : 10+43*i+j ≠ 1),
      ite_eq_right (by omega : 10+43*i+j ≠ 2),ite_eq_right (by omega : ¬10+43*i+j < 10),
      ite_eq_left (by omega : 10+43*i+j < 440),show (10+43*i+j-10)/43 = i by omega,
      show (10+43*i+j-10)%43 = j by omega,Int.cast_one,one_mul]
  · rename_i hi
    simp [h.fst.outside h.left i j hi]

theorem BoundedFrame.second_grid {f : Polynomial K} (h : BoundedFrame r P Q f J d)
    (U : Polynomial K) (g : K) : Represents (assignment P Q U J d g) (grid r 7) Q := by
  intro i j
  unfold grid
  split
  · rename_i hi
    simp only [slot,ite_true,
      aux_val (by omega : 440+43*i+j < 1536)]
    simp only [data,ite_eq_right (by omega : 440+43*i+j ≠ 0),ite_eq_right (by omega : 440+43*i+j ≠ 1),
      ite_eq_right (by omega : 440+43*i+j ≠ 2),ite_eq_right (by omega : ¬440+43*i+j < 10),
      ite_eq_right (by omega : ¬440+43*i+j < 440),show (440+43*i+j-440)/43 = i by omega,
      show (440+43*i+j-440)%43 = j by omega,Int.cast_one,one_mul]
  · rename_i hi
    simp [h.snd.outside h.right i j hi]

end
end J2.OneFortySeven

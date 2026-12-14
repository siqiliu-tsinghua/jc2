module

public import J2.TwoFiftyTwo.Spectrum.Edge
public import J2.Check.Bracket
public import J2.Check.Labels
public import J2.Check.Relation

/-! # Coefficient labels for the two weighted triangles -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum
open MvPolynomial Check

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e J : K}
    {σ : ℕ → K} {i j : ℕ}

def slot (k i j : ℕ) := label (k*78+i*13+j)

def grid (k : ℕ) : Table := fun i j =>
  if 2*i+j ≤ 5+7*k ∧ i ≤ j+1+2*k then (slot k i j,1) else (0,0)

def jacobian := label 156
def origin := label 157
def bend := label 158
def cross := label 159
def slope := label 160

def read (P Q : Plane K) (a c d e J : K) (s : ℕ) : K :=
  if s < 156 then entry (if s < 78 then P else Q) (s%78/13) (s%13)
  else if s = 156 then J else if s = 157 then a else if s = 158 then e
  else if s = 159 then 2*c+d else J*e

def inputs (P Q : Plane K) (a c d e J : K) (s : ℕ) :=
  read P Q a c d e J (decode s)

theorem read_slot {k : ℕ} (hk : k ≤ 1) (hi : i ≤ 5) (hj : j ≤ 12) :
    value (inputs P Q a c d e J) (slot k i j) =
      entry (if k = 0 then P else Q) i j := by
  unfold slot inputs
  rw [value_label _ (by omega)]
  unfold read
  split_ifs <;> first | omega | congr 1 <;> omega

theorem read_p (hi : i ≤ 5) (hj : j ≤ 12) :
    value (inputs P Q a c d e J) (slot 0 i j) = entry P i j :=
  read_slot (k := 0) (by decide) hi hj

theorem read_q (hi : i ≤ 5) (hj : j ≤ 12) :
    value (inputs P Q a c d e J) (slot 1 i j) = entry Q i j :=
  read_slot (k := 1) (by decide) hi hj

theorem read_jacobian : value (inputs P Q a c d e J) jacobian = J := by
  unfold inputs jacobian
  rw [value_label _ (by decide)]
  rfl

theorem read_origin : value (inputs P Q a c d e J) origin = a := by
  unfold inputs origin
  rw [value_label _ (by decide)]
  rfl

theorem read_bend : value (inputs P Q a c d e J) bend = e := by
  unfold inputs bend
  rw [value_label _ (by decide)]
  rfl

theorem read_cross : value (inputs P Q a c d e J) cross = 2*c+d := by
  unfold inputs cross
  rw [value_label _ (by decide)]
  rfl

theorem read_slope : value (inputs P Q a c d e J) slope = J*e := by
  unfold inputs slope
  rw [value_label _ (by decide)]
  rfl

theorem Pair.grids (h : Pair P Q a c d e J) {k : ℕ} (hk : k ≤ 1) :
    Represents (inputs P Q a c d e J) (grid k) (if k = 0 then P else Q) := by
  intro i j
  unfold grid
  split
  · rw [Int.cast_one,one_mul]
    exact read_slot hk (by omega) (by omega)
  rename_i ht
  rw [Int.cast_zero,zero_mul]
  symm
  by_contra hn
  split at hn
  · have h₁ := h.p _ (mem_support_iff.mpr hn)
    have h₂ := h.left _ (mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at h₁ h₂
    omega
  · have h₁ := h.q _ (mem_support_iff.mpr hn)
    have h₂ := h.right _ (mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at h₁ h₂
    omega

def term (i j m n u v : ℕ) (z : ℤ) : Row :=
  if m = i ∧ n = j then [(u,v,z)] else []

def source (i j : ℕ) : Row :=
  term i j 7 3 jacobian 1 1 ++ term i j 6 2 slope 1 2 ++
  term i j 5 2 jacobian cross 1 ++ term i j 5 1 slope bend 1 ++
  term i j 4 2 jacobian origin 2

def system : System := fun i j =>
  if i = 8 then
    if j = 0 then [(slot 0 1 0,1,1),(slot 0 2 1,bend,-1)]
    else [(slope,1,1),(jacobian,bend,-1)]
  else if 10 ≤ 2*i+j then bracket (grid 0) (grid 1) i j ++ source i j else []

theorem row_append (σ : ℕ → K) (p q : Row) :
    rowValue σ (p++q) = rowValue σ p+rowValue σ q := by simp [rowValue]

theorem row_term (σ : ℕ → K) (i j m n u v : ℕ) (z : ℤ) :
    rowValue σ (term i j m n u v z) =
      if m = i ∧ n = j then (z:K)*value σ u*value σ v else 0 := by
  unfold term
  split <;> simp [rowValue]

theorem row_source (h : 10 ≤ 2*i+j) :
    rowValue (inputs P Q a c d e J) (source i j) =
      entry (x K*y K*(C J*den a c d e)) i j := by
  have he : x K*y K*(C J*den a c d e) =
      C J*(x K^7*y K^3)+C (2*(J*e))*(x K^6*y K^2)+C (J*(2*c+d))*(x K^5*y K^2)+
      C (J*e*e)*(x K^5*y K^1)+C (2*J*a)*(x K^4*y K^2)+
      C (J*e*(2*c+d))*(x K^4*y K^1)+C (J*(2*a*e+c*(c+d)))*(x K^3*y K^1)+
      C (J*a*(2*c+d))*(x K^2*y K^1)+C (J*a^2)*(x K^1*y K^1) := by
    simp only [den,line,map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [he]
  simp only [source,row_append,row_term,read_slope,read_bend,read_cross,read_jacobian,read_origin,
    value_one,Int.cast_one,Int.cast_ofNat,one_mul,mul_one,entry_add,entry_monomial,
    ite_eq_right (by omega : ¬(4 = i ∧ 1 = j)),ite_eq_right (by omega : ¬(3 = i ∧ 1 = j)),
    ite_eq_right (by omega : ¬(2 = i ∧ 1 = j)),ite_eq_right (by omega : ¬(1 = i ∧ 1 = j)),add_zero]

theorem Pair.solution (h : Pair P Q a c d e J) :
    Solution (inputs P Q a c d e J) system := by
  intro i j
  unfold system
  split
  · split
    · simp only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        read_p (by decide : 1 ≤ 5) (by decide : 0 ≤ 12),
        read_p (by decide : 2 ≤ 5) (by decide : 1 ≤ 12),read_bend,value_one,h.slope]
      norm_num
    · simp [rowValue,value_one,read_slope,read_bend,read_jacobian]
  split
  · rename_i hi
    rw [row_append,row_bracket (h.grids (k := 0) (by decide)) (h.grids (k := 1) (by decide)),
      row_source hi]
    simp [h.source]
  simp [rowValue]

end J2.TwoFiftyTwo.Spectrum

module

public import J2.TwoTen.Ten.Reduction
public import J2.Check.Local
public import J2.Check.Cascade
public import J2.Check.Labels
public import J2.Check.Shear

/-! # Labeling the rectangular tables and the six parameters -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open Check

variable {K : Type*} [Field K] {P Q : Plane K} {s : ℕ} {e δ c a m J : K} {σ : ℕ → K}

def jacCode := label 200
def scaleCode := label 201
def delta := label 202
def gamma := label 203
def alpha := label 204
def beta := label 205

def code (s i j : ℕ) := label ((s-3)*55 + i*11 + j)

def grid (s : ℕ) : Check.Table := fun i j =>
  if i ≤ s ∧ j ≤ 2*s then
    if i = 0 ∧ j = 2*s then (1,1)
    else if i = 0 ∧ 3*j < s ∨ i = s ∧ j = 0 ∨ s = 5 ∧ i = 2 ∧ j = 6 then (0,0)
    else (code s i j,1)
  else (0,0)

def data (P Q : Plane K) (J e δ c a m : K) (k : ℕ) : K :=
  if k = 200 then J else if k = 201 then e else if k = 202 then δ else
    if k = 203 then c else if k = 204 then a else if k = 205 then m else
    entry (if k < 110 then P else Q) (k%110/11) (k%11)

def inputs (P Q : Plane K) (J e δ c a m : K) (k : ℕ) := data P Q J e δ c a m (decode k)

theorem Form.grid_ok (h : Form s e δ a m P)
    (hi : ∀ i j, i ≤ s → j ≤ 2*s → value σ (code s i j) = entry P i j)
    (ht : entry P 0 (2*s) = 1) (hz : entry P s 0 = 0) (hs : s = 5 → entry P 2 6 = 0) :
    Represents σ (grid s) P := by
  intro i j
  unfold grid
  split
  · rename_i hn
    split
    · rename_i hh
      rw [hh.1,hh.2,ht]; simp [value_one]
    split
    · rename_i hh
      rcases hh with ⟨rfl,hj⟩ | ⟨rfl,rfl⟩ | ⟨he,rfl,rfl⟩
      · simp [h.zero hj]
      · simp [hz]
      · simp [hs he]
    simpa only [Int.cast_one,one_mul] using hi i j hn.1 hn.2
  · simp [h.rect.off (i := i) (j := j) (by omega)]

theorem read_p (P Q : Plane K) (J e δ c a m : K) (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 2*3) :
    value (inputs P Q J e δ c a m) (code 3 i j) = entry P i j := by
  unfold inputs code
  norm_num
  rw [value_label _ (by omega)]
  unfold data
  split_ifs <;> first | omega | congr 1 <;> omega

theorem read_q (P Q : Plane K) (J e δ c a m : K) (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2*5) :
    value (inputs P Q J e δ c a m) (code 5 i j) = entry Q i j := by
  unfold inputs code
  norm_num
  rw [value_label _ (by omega)]
  unfold data
  split_ifs <;> first | omega | congr 1 <;> omega

theorem Reduced.grids (g : Reduced P Q J e δ c a m) :
    Represents (inputs P Q J e δ c a m) (grid 3) P ∧
      Represents (inputs P Q J e δ c a m) (grid 5) Q :=
  ⟨g.left.grid_ok (read_p _ _ _ _ _ _ _ _) g.p g.first (by omega),
   g.right.grid_ok (read_q _ _ _ _ _ _ _ _) g.q g.second (fun _ => g.elim)⟩

theorem read_jacCode (P Q : Plane K) (J e δ c a m : K) :
    value (inputs P Q J e δ c a m) jacCode = J := by
  unfold inputs jacCode
  rw [value_label _ (by decide)]
  rfl

theorem read_scaleCode (P Q : Plane K) (J e δ c a m : K) :
    value (inputs P Q J e δ c a m) scaleCode = e := by
  unfold inputs scaleCode
  rw [value_label _ (by decide)]
  rfl

theorem read_delta (P Q : Plane K) (J e δ c a m : K) :
    value (inputs P Q J e δ c a m) delta = δ := by
  unfold inputs delta
  rw [value_label _ (by decide)]
  rfl

theorem read_gamma (P Q : Plane K) (J e δ c a m : K) :
    value (inputs P Q J e δ c a m) gamma = c := by
  unfold inputs gamma
  rw [value_label _ (by decide)]
  rfl

theorem read_alpha (P Q : Plane K) (J e δ c a m : K) :
    value (inputs P Q J e δ c a m) alpha = a := by
  unfold inputs alpha
  rw [value_label _ (by decide)]
  rfl

theorem read_beta (P Q : Plane K) (J e δ c a m : K) :
    value (inputs P Q J e δ c a m) beta = m := by
  unfold inputs beta
  rw [value_label _ (by decide)]
  rfl

theorem Reduced.last (g : Reduced P Q J e δ c a m) :
    value (inputs P Q J e δ c a m) (code 3 0 1) ≠ 0 := by
  have ht := (g.pure g.jn).product
  rw [head_entry (by decide),head_entry (by decide)] at ht
  rw [read_p _ _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  exact left_ne_zero_of_mul (ht.symm.trans_ne g.jn)

theorem Reduced.change (g : Reduced P Q J e δ c a m) {u : K} (hu : u ≠ 0) :
    Reduced (dilate 1 u⁻¹ (u^6) P) (dilate 1 u⁻¹ (u^10) Q) (u^13*J) e
      (δ*u) (c*u) (a*u) (m*u) := by
  refine ⟨g.toMonic.change hu,?_,mul_ne_zero (pow_ne_zero _ hu) g.jn,?_⟩
  · constructor <;> simp [entry_dilate,g.first,g.second,g.elim]
  obtain ⟨i,hi⟩ := g.live
  refine ⟨i,?_⟩
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i <;> simp [coord,hu] at hi ⊢ <;> exact hi
  all_goals
    simp [coord,entry_dilate,hu] at hi ⊢
    exact hi

theorem Reduced.normal (g : Reduced P Q J e δ c a m)
    (ha : value (inputs P Q J e δ c a m) (code 3 0 5) ≠ 0) :
    ∃ (U V : Plane K) (κ d l t r : K), Reduced U V κ e d l t r ∧
      value (inputs U V κ e d l t r) (code 3 0 5) = 1 := by
  rw [read_p _ _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at ha
  refine ⟨_,_,_,_,_,_,_,g.change (inv_ne_zero ha),?_⟩
  rw [read_p _ _ _ _ _ _ _ _ _ _ (by decide) (by decide),entry_dilate,pow_zero,one_mul,inv_inv]
  field_simp

def cornerRows : System := fun _ j =>
  localRow 3 5 (grid 3) (grid 5) 0 j ++ (if j = 3 then [(jacCode,1,-1)] else [])

theorem Reduced.corner (g : Reduced P Q J e δ c a m) :
    Solution (inputs P Q J e δ c a m) cornerRows := by
  intro _ j
  have he : border (y K*localJac 3 5 P Q) = Polynomial.C J*Polynomial.X^3 := by
    rw [g.eqn]
    simp [target,path]
    ring
  have ht := local_row g.grids.1 g.grids.2 3 5 0 j
  rw [entry,← border_coeff,he,Polynomial.coeff_C_mul_X_pow] at ht
  have hh (p q : Row) (σ : ℕ → K) :
      rowValue σ (p++q) = rowValue σ p + rowValue σ q := by simp [rowValue]
  rw [cornerRows,hh,ht]
  by_cases hj : j = 3 <;> simp [hj,rowValue,read_jacCode,value_one]

end J2.TwoTen.Ten

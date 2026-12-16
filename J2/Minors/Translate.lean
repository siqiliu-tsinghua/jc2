module

public import J2.Minors.Blocks

/-! # Translation of mixed residue minors without division -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel

variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]}

/-- A finite list of residues read at the same local factor. -/
def Table (P Q B : Plane K) (m N d : ℕ) (M : ℕ → K[X]) : Prop :=
  ∀ j ≤ 2*d, Read P (y K^j*Q) B m N (M j)

def block (M : ℕ → K[X]) (I J : Fin h → ℕ) : Matrix (Fin h) (Fin h) K[X] :=
  .of fun r s => M (I r+J s)

/-- The residue against the weight Y^a (Y+z)^b, after moving z to zero. -/
def mixed (z : K) (M : ℕ → K[X]) : ℕ → ℕ → K[X]
  | 0,b => M b
  | a+1,b => mixed z M a (b+1) - C z * mixed z M a b

theorem Table.mixed_read (t : Table P Q B m N d M) (hm : 0 < m) (z : K)
    (hdeg : a+b ≤ 2*d) :
    Read (center z P) (y K^a*(y K+MvPolynomial.C z)^b*center z Q)
      (center z B) m N (mixed z M a b) := by
  induction a generalizing b with
  | zero =>
    have h := (t b (by omega)).centered hm z
    rw [map_mul,map_pow,show center z (y K) = y K+MvPolynomial.C z from subst_y ..] at h
    rw [mixed,pow_zero,one_mul]
    exact h
  | succ a ih =>
    have s := (ih (b := b+1) (by omega)).add ((ih (b := b) (by omega)).scale (-z))
    rw [mixed,sub_eq_add_neg,← neg_mul,← map_neg]
    convert s using 2
    rw [map_neg,pow_succ,pow_succ]
    ring

theorem Table.centered (t : Table P Q B m N d M) (hm : 0 < m) (z : K) :
    Table (center z P) (center z Q) (center z B) m N d (fun j => mixed z M j 0) := by
  intro j hj
  simpa only [pow_zero,mul_one] using t.mixed_read hm z (a := j) (b := 0) hj

private def grid (z : K) (M : ℕ → K[X]) (I U J V : Fin h → ℕ) :=
  Matrix.of fun r s => mixed z M (I r+J s) (U r+V s)

private theorem tr (z : K) (M : ℕ → K[X]) (I U J V : Fin h → ℕ) :
    (grid z M I U J V)ᵀ = grid z M J V I U := by
  ext r s : 2
  simp [grid,add_comm]

private theorem reduce {I U : Fin h → ℕ} (hU : ∀ r, I r+U r ≤ d)
    (ha : (grid z M I U J V).det.coeff i ≠ 0) :
    ∃ T : Fin h → ℕ, (∀ r, T r ≤ d) ∧ (grid z M T 0 J V).det.coeff i ≠ 0 := by
  classical
  by_cases hu : U = 0
  · subst U
    exact ⟨I,hU,ha⟩
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hu
  obtain ⟨u,he⟩ := Nat.exists_eq_succ_of_ne_zero hr
  let S := Function.update U r u
  let T := Function.update I r (I r+1)
  have hs : (∑ j, S j) < ∑ j, U j := by
    apply Finset.sum_lt_sum _ ⟨r,Finset.mem_univ _,by simp [S,he]⟩
    intro j _
    by_cases hj : j = r
    · subst j
      simp [S,he]
    simp [S,hj]
  let A := grid z M I U J V
  let G := grid z M T S J V
  let H := grid z M I S J V
  have e : A r = G r+C z • H r := by
    funext s
    simp only [A,G,H,grid,of_apply,S,T,Function.update_self,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,he,Nat.succ_add,mixed,sub_add_cancel]
  have eg : A.updateRow r (G r) = G := by
    ext j s : 2
    by_cases hj : j = r
    · subst j
      rw [updateRow_self]
    rw [updateRow_ne hj]
    simp [G,A,grid,S,T,hj]
  have eh : A.updateRow r (H r) = H := by
    ext j s : 2
    by_cases hj : j = r
    · subst j
      rw [updateRow_self]
    rw [updateRow_ne hj]
    simp [H,A,grid,S,hj]
  have hd : A.det = G.det+C z*H.det := by
    calc
      _ = (A.updateRow r (A r)).det := by rw [updateRow_eq_self]
      _ = _ := by rw [e,det_updateRow_add,det_updateRow_smul,eg,eh]
  change A.det.coeff i ≠ 0 at ha
  rw [hd,coeff_add,coeff_C_mul] at ha
  by_cases hg : G.det.coeff i = 0
  · rw [hg,zero_add] at ha
    refine reduce (U := S) (I := I) ?_ (right_ne_zero_of_mul ha)
    intro j
    specialize hU j
    by_cases hj : j = r
    · subst j
      simp [S]
      omega
    simpa [S,hj] using hU
  refine reduce (U := S) (I := T) ?_ hg
  intro j
  specialize hU j
  by_cases hj : j = r
  · subst j
    simp [T,S]
    omega
  simpa [S,T,hj] using hU
termination_by ∑ j, U j
decreasing_by all_goals exact hs

/-- A nonzero minor survives translation, possibly with smaller row and column indices. -/
theorem translate (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (ha : (block M I J).det.coeff i ≠ 0) (z : K) :
    ∃ R S : Fin h → ℕ, (∀ r, R r ≤ d) ∧ (∀ s, S s ≤ d) ∧
      (block (fun j => mixed z M j 0) R S).det.coeff i ≠ 0 := by
  have hi : (grid z M 0 I 0 J).det.coeff i ≠ 0 := ha
  obtain ⟨R,hr,hr'⟩ := reduce (I := 0) (by simpa using hI : ∀ r, (0 : Fin h → ℕ) r+I r ≤ d) hi
  rw [← det_transpose,tr] at hr'
  obtain ⟨S,hs,hs'⟩ := reduce (I := 0) (by simpa using hJ : ∀ r, (0 : Fin h → ℕ) r+J r ≤ d) hr'
  rw [← det_transpose,tr] at hs'
  exact ⟨R,S,hr,hs,hs'⟩

end J2.Minors

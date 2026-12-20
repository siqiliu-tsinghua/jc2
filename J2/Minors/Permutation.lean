module

public import J2.Minors.Diagonal

/-! # A nonzero first minor from the entries of a permutation -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel

variable {K : Type*} [Field K] {P Q B : Plane K}
    {m N d n r : ℕ} {M : ℕ → K[X]} {f g : K[X]}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem expanded_at {b : ℕ} (hb : 0 < b) (h : ∀ i, b*i < r → f.coeff i = 0) :
    At r (expand K b f) ((expand K b f).coeff r) := by
  have hd : X^r ∣ expand K b f := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_expand hb]
    split
    · exact h _ ((Nat.mul_div_le i b).trans_lt hi)
    exact rfl
  obtain ⟨w,he⟩ := hd
  exact ⟨w,he,by rw [he,← coeff_zero_eq_eval_zero]; simpa using
    (coeff_X_pow_mul w r 0).symm⟩

theorem Table.permuted {b : ℕ} (t : Table P Q B m N d M)
    (e : ι ≃ Fin (d+1)) (w : ι → Plane K)
    (hw : ∀ r, Low (w r) (d+1)) (hf : FreeBorder w)
    (p : Equiv.Perm ι) (a c : ι → ℕ) (hb : 0 < b)
    (hs : (∑ i, a i)+(∑ i, c i) = n*b) (hp : ∀ i, b ∣ a i+c (p i))
    (h : ∀ r s g, Read P (w r*w s*Q) B m N g → ∀ i, b*i ≤ a r+c s →
      (g.coeff i ≠ 0 ↔ b*i = a r+c s ∧ s = p r)) :
    Sharp (principal M (d+1)).det n := by
  obtain ⟨A,ha,u,hu,he⟩ := t.moving e w hw hf
  let π := (expand K b).toRingHom
  let G : Matrix ι ι K := .of fun r s => (expand K b (A r s)).coeff (a r+c s)
  have hsupp (r s : ι) : G r s ≠ 0 ↔ s = p r := by
    simp only [G,Matrix.of_apply,coeff_expand hb]
    split
    next hd =>
      have hv := Nat.mul_div_cancel' hd
      exact (h _ _ _ (ha r s) _ hv.le).trans (and_iff_right hv)
    next hd =>
      simp only [ne_eq,not_true,false_iff]
      rintro rfl
      exact hd (hp r)
  have hv : G.det ≠ 0 := by
    have heq : G.submatrix id p = Matrix.diagonal (fun i => G i (p i)) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      rw [Matrix.diagonal_apply_ne _ hij,Matrix.submatrix_apply,id_eq]
      exact not_ne_iff.mp (fun h => hij (p.injective ((hsupp i (p j)).mp h).symm))
    intro hz
    have hn : (G.submatrix id p).det ≠ 0 := by
      rw [heq,Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (hsupp _ _).mpr rfl
    exact hn (by rw [Matrix.det_permute',hz,mul_zero])
  have ht (r s : ι) : At (a r+c s) (π.mapMatrix A r s) (G r s) := by
    apply expanded_at hb
    intro i hi
    exact not_ne_iff.mp (fun hn => hi.ne ((h r s _ (ha r s) i hi.le).mp hn).1)
  have hd := At.det (r := a) (s := c) ht
  rw [hs,← RingHom.map_det,he] at hd
  change At (n*b) (expand K b _) _ at hd
  have hn := hd.coeff.trans_ne hv
  rw [coeff_expand_mul hb] at hn
  refine Sharp.of_mul hu ⟨X_pow_dvd_iff.mpr ?_,hn⟩
  intro i hi
  have hl := (hd.smaller (Nat.mul_lt_mul_of_pos_right hi hb)).coeff
  rwa [coeff_expand_mul hb] at hl

end J2.Minors

module

public import J2.Minors.Moving

/-! # A diagonal first coefficient after doubling the grading -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel

variable {K : Type*} [Field K] {P Q B : Plane K}
    {m N d n r : ℕ} {M : ℕ → K[X]} {f g : K[X]}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

def Sharp (f : K[X]) (n : ℕ) : Prop :=
  X^n ∣ f ∧ f.coeff n ≠ 0

theorem Sharp.of_mul (hg : g.eval 0 ≠ 0) (h : Sharp (g*f) n) : Sharp f n := by
  have hn : IsCoprime (X^n) g := by
    have hc : IsCoprime (X : K[X]) g := by
      rw [irreducible_X.coprime_iff_not_dvd,X_dvd_iff,coeff_zero_eq_eval_zero]
      exact hg
    exact hc.pow_left
  have hd := hn.dvd_of_dvd_mul_left h.1
  refine ⟨hd,fun he => h.2 ?_⟩
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have ht := Finset.mem_antidiagonal.mp hij
  rw [show f.coeff j = 0 from (show j ≤ n by omega).eq_or_lt.elim
    (fun e => e.symm ▸ he) (X_pow_dvd_iff.mp hd j),mul_zero]

theorem diagonal_at (h : ∀ i, 2*i < r → f.coeff i = 0) :
    At r (expand K 2 f) ((expand K 2 f).coeff r) := by
  have hd : X^r ∣ expand K 2 f := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_expand (by decide)]
    split
    · exact h _ (by omega)
    exact rfl
  obtain ⟨w,he⟩ := hd
  exact ⟨w,he,by rw [he,← coeff_zero_eq_eval_zero]; simpa using
    (coeff_X_pow_mul w r 0).symm⟩

theorem Table.diagonal (t : Table P Q B m N d M)
    (e : ι ≃ Fin (d+1)) (w : ι → Plane K)
    (hw : ∀ r, Low (w r) (d+1)) (hf : FreeBorder w)
    (step : ι → ℕ) (hs : ∑ i, step i = n)
    (h : ∀ r s g, Read P (w r*w s*Q) B m N g → ∀ i, 2*i ≤ step r+step s →
      (g.coeff i ≠ 0 ↔ 2*i = step r+step s ∧ r = s)) :
    Sharp (principal M (d+1)).det n := by
  obtain ⟨A,ha,u,hu,he⟩ := t.moving e w hw hf
  let π := (expand K 2).toRingHom
  let v (r : ι) := (A r r).coeff (step r)
  have hv : (Matrix.diagonal v).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun r _ =>
      (h r r _ (ha r r) (step r) (by omega)).mpr ⟨by omega,rfl⟩
  have ht (r s : ι) : At (step r+step s) (π.mapMatrix A r s) (Matrix.diagonal v r s) := by
    change At _ (expand K 2 (A r s)) _
    have hx := diagonal_at (r := step r+step s) (f := A r s) (fun i hi => by
      by_contra hn
      exact hi.ne ((h r s _ (ha r s) i hi.le).mp hn).1)
    by_cases ec : r = s
    · subst s
      rw [Matrix.diagonal_apply_eq]
      rw [← two_mul,mul_comm 2,coeff_expand_mul (by decide)] at hx
      simpa [v,mul_two] using hx
    have hz : (expand K 2 (A r s)).coeff (step r+step s) = 0 := by
      rw [coeff_expand (by decide)]
      split
      · by_contra hn
        exact ec ((h r s _ (ha r s) _ (by omega)).mp hn).2
      exact rfl
    rwa [Matrix.diagonal_apply_ne _ ec,← hz]
  have hd := At.det (r := step) (s := step) ht
  rw [hs,← mul_two,← RingHom.map_det,he] at hd
  change At (n*2) (expand K 2 _) _ at hd
  have hn := hd.coeff.trans_ne hv
  rw [coeff_expand_mul (by decide)] at hn
  refine Sharp.of_mul hu ⟨X_pow_dvd_iff.mpr ?_,hn⟩
  intro i hi
  have hl := (hd.smaller (show i*2 < n*2 by omega)).coeff
  rwa [coeff_expand_mul (by decide)] at hl

end J2.Minors

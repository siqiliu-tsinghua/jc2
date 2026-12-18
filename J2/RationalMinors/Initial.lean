module

public import J2.RationalMinors.Cap
public import J2.Minors.Leading

/-! # Rank restrictions on the initial coefficients of a moment table -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] {P Q B D : Plane K} {M L : ℕ → K[X]} {f g : K[X]}
    {m N d h i j : ℕ} {z : K}
variable {w k e n : ℕ}

theorem Cap.leading (hc : Cap m w k e N d M) (hh : 0 < h) (hs : h ≤ d+1)
    (hi : h*i < N) (he : h*e+h*h*k ≤ n+h*i) (hn : n*m < h*h*w)
    (hv : ∀ j, j ≤ 2*d → X^i ∣ M j) :
    (Matrix.of fun r s : Fin h => (M (r.val+s.val)).coeff i).det = 0 := by
  let A := Matrix.of fun r s : Fin h => (M (r.val+s.val)).coeff i
  have ha : At (h*i) (principal M h).det A.det := by
    have hx (r s : Fin h) : At (i+0) (principal M h r s) (A r s) := by
      change At i (M (r.val+s.val)) ((M (r.val+s.val)).coeff i)
      obtain ⟨G,hG⟩ := hv (r.val+s.val) (by omega)
      exact ⟨G,hG,by simpa [hG,coeff_zero_eq_eval_zero] using (coeff_X_pow_mul G i 0).symm⟩
    simpa using At.det (A := principal M h) (G := A) (r := fun _ => i) (s := fun _ => 0) hx
  rw [← ha.coeff]
  apply hc hh hs hi he hn
  obtain ⟨g,hg,_⟩ := ha
  exact ⟨g,hg⟩

theorem Cap.first_two (hc : Cap m w k e N 1 M) (hi : 2*i < N)
    (he : e+k ≤ n+i) (hn : n*m < w) {l : ℕ} (he' : 2*e+4*k ≤ l+2*i)
    (hn' : l*m < 4*w) (hv : ∀ j, j ≤ 2 → X^i ∣ M j) :
    (M 0).coeff i = 0 ∧ (M 1).coeff i = 0 := by
  have h₀ := hc.leading (h := 1) (i := i) (n := n) (by decide) (by decide)
    (by omega) (by simpa) (by simpa) hv
  rw [Matrix.det_fin_one] at h₀
  change (M 0).coeff i = 0 at h₀
  have h₁ := hc.leading (h := 2) (i := i) (n := l) (by decide) (by decide) hi he' hn' hv
  rw [Matrix.det_fin_two] at h₁
  change (M 0).coeff i * (M 2).coeff i - (M 1).coeff i * (M 1).coeff i = 0 at h₁
  rw [h₀,zero_mul,zero_sub,neg_eq_zero,mul_self_eq_zero] at h₁
  exact ⟨h₀,h₁⟩

end J2.RationalMinors

module

public import J2.Minors.Weights
public import J2.Univariate.Cauchy

/-! # Adding polynomial weights to a principal Hankel block -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Hankel

variable {K : Type*} [Field K] {M : ℕ → K[X]} {n k l a : ℕ} {f g : K[X]}

/-- Prepend a polynomial weight to the monomials of degree below `n`. -/
def augmentedWeights (n : ℕ) (f : K[X]) : Fin (n+1) → K[X] :=
  Fin.cons f (fun i : Fin n => X^i.val)

def added (n : ℕ) (i : ℕ) : Fin (n+1) → ℕ := Fin.cons i (fun r : Fin n => r.val)

/-- Add one arbitrary weight before the first n monomials on each side. -/
def augmented (M : ℕ → K[X]) (n : ℕ) (f g : K[X]) : Matrix (Fin (n+1)) (Fin (n+1)) K[X] :=
  Matrix.of fun i j => Moment.functional M (augmentedWeights n f i * augmentedWeights n g j)

theorem augmented_swap (M : ℕ → K[X]) (n : ℕ) (f g : K[X]) :
    (augmented M n f g).det = (augmented M n g f).det := by
  rw [← det_transpose]
  congr 1
  ext i j : 1
  simp [augmented,mul_comm]

private theorem replace (M : ℕ → K[X]) (n : ℕ) (f g : K[X]) :
    augmented M n f g =
      (augmented M n 0 g).updateRow 0 (fun j => Moment.functional M (f*augmentedWeights n g j)) := by
  ext i j : 1
  cases i using Fin.cases with
  | zero => simp [augmented,augmentedWeights]
  | succ i => simp [augmented,augmentedWeights]

theorem augmented_left (hg : ∀ i ≤ k, (augmented M n (X^i) g).det.coeff a = 0)
    (hf : f.natDegree ≤ k) : (augmented M n f g).det.coeff a = 0 := by
  refine induction_with_natDegree_le (fun p => (augmented M n p g).det.coeff a = 0) k ?_ ?_ ?_ f hf
  · have hz : (augmented M n 0 g).det = 0 := by
      rw [det_succ_row_zero]
      simp [augmented,augmentedWeights]
    rw [hz,coeff_zero]
  · intro i r _ hi
    have he : (fun j => Moment.functional M ((C r*X^i)*augmentedWeights n g j)) =
        C r • (fun j => Moment.functional M (X^i*augmentedWeights n g j)) := by
      funext j
      rw [mul_assoc,← smul_eq_C_mul,map_smul,Pi.smul_apply,smul_eq_C_mul,smul_eq_mul]
    rw [replace,he,det_updateRow_smul,← replace,coeff_C_mul,hg i hi,mul_zero]
  intro p q _ _ hp hq
  have he : (fun j => Moment.functional M ((p+q)*augmentedWeights n g j)) =
      (fun j => Moment.functional M (p*augmentedWeights n g j))+
        (fun j => Moment.functional M (q*augmentedWeights n g j)) := by
    funext j
    rw [add_mul,map_add,Pi.add_apply]
  rw [replace,he,det_updateRow_add,← replace,← replace,coeff_add,hp,hq,add_zero]

theorem augmented_zero
    (h : ∀ i ≤ k, ∀ j ≤ l, (block M (added n i) (added n j)).det.coeff a = 0)
    (hf : f.natDegree ≤ k) (hg : g.natDegree ≤ l) :
    (augmented M n f g).det.coeff a = 0 := by
  apply augmented_left _ hf
  intro i hi
  rw [augmented_swap]
  apply augmented_left _ hg
  intro j hj
  have he : augmented M n (X^i) (X^j) = block M (added n i) (added n j) := by
    ext r s : 1
    have hx (d) (r : Fin (n+1)) : augmentedWeights n (X^d : K[X]) r = X^(added n d r) := by
      cases r using Fin.cases <;> simp [augmentedWeights,added]
    simp only [augmented,block,Matrix.of_apply,hx,← pow_add,Moment.functional_pow]
  rw [augmented_swap,he,h i hi j hj]

/-- If f and g annihilate the initial moments, adding them detects the
next coefficient of the moment of their product. -/
theorem augmented_next (n : ℕ) {μ ν : K[X] →ₗ[K] K}
    (h : ∀ p : K[X], At a (Moment.functional M p) (μ p))
    (hf : ∀ p : K[X], At (a+1) (Moment.functional M (f*p)) (ν (f*p)))
    (hg : ∀ p : K[X], μ (p*g) = 0) :
    (augmented M n f g).det.coeff (a+1+n*a) =
      ν (f*g)*(principal M n).det.coeff (n*a) := by
  let D := Matrix.of fun i j : Fin n => μ (X^(i.val+j.val))
  have hd : (principal M n).det.coeff (n*a) = D.det := by
    have he := At.det (A:=principal M n) (G:=D) (r:=fun _ => a) (s:=fun _ => 0)
      (fun i j => by
        simp only [principal,block,D,Matrix.of_apply,add_zero]
        simpa only [Moment.functional_pow] using h (X^(i.val+j.val)))
    simpa using he.coeff
  let G : Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of fun i j =>
    if i = 0 then ν (f*augmentedWeights n g j) else μ (augmentedWeights n f i*augmentedWeights n g j)
  have he := At.det (A:=augmented M n f g) (G:=G) (r:=fun i => if i = 0 then a+1 else a)
    (s:=fun _ => 0) (fun i j => by
      simp only [augmented,G,Matrix.of_apply,add_zero]
      by_cases hi : i = 0
      · subst i;simpa [augmentedWeights] using hf (augmentedWeights n g j)
      simpa only [ite_eq_right hi] using h (augmentedWeights n f i*augmentedWeights n g j))
  have he' : (augmented M n f g).det.coeff (a+1+n*a) = G.det := by
    simpa [Fin.sum_univ_succ] using he.coeff
  rw [he',hd,det_succ_column_zero,Fin.sum_univ_succ]
  have hz (i : Fin n) : G i.succ 0 = 0 := by simp [G,augmentedWeights,hg]
  have hs : G.submatrix (0 : Fin (n+1)).succAbove Fin.succ = D := by
    ext i j
    simp [G,D,augmentedWeights,pow_add]
  rw [hs]
  simp only [hz,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  simp [G,augmentedWeights]

end J2.Minors

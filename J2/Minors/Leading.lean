module

public import J2.Minors.Blocks

/-! # Extracting the first possible determinant coefficient after scaling rows and columns -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel

variable {K : Type*} [Field K] {f g : K[X]} {n m i N a b : ℕ} {v w : K}

/-- The coefficient at a chosen lower bound for the order, allowed to be zero. -/
def At (n : ℕ) (f : K[X]) (v : K) : Prop :=
  ∃ g, f = X^n*g ∧ g.eval 0 = v

namespace At

theorem coeff (h : At n f v) : f.coeff n = v := by
  obtain ⟨g,rfl,hg⟩ := h
  simpa only [zero_add,coeff_zero_eq_eval_zero] using (coeff_X_pow_mul g n 0).trans
    ((coeff_zero_eq_eval_zero g).trans hg)

theorem add (h : At n f v) (t : At n g w) : At n (f+g) (v+w) := by
  obtain ⟨F,rfl,hf⟩ := h
  obtain ⟨G,rfl,hg⟩ := t
  exact ⟨F+G,(mul_add ..).symm,by rw [eval_add,hf,hg]⟩

theorem zero (hd : X^m ∣ f) (hn : n < m) : At n f 0 := by
  obtain ⟨g,rfl⟩ := pow_dvd_pow X hn |>.trans hd
  exact ⟨X*g,by rw [pow_succ,mul_assoc],by simp⟩

theorem smaller (t : At m f v) (hn : n < m) : At n f 0 := by
  obtain ⟨g,rfl,_⟩ := t
  exact zero (dvd_mul_right _ _) hn

theorem congr (t : At n g v) (hd : X^m ∣ f-g) (hn : n < m) : At n f v := by
  simpa using (zero hd hn).add t

theorem expand_congr (t : At n (expand K b g) v) (hd : X^m ∣ f-g) (hn : n < b*m) :
    At n (expand K b f) v := by
  apply t.congr _ hn
  simpa only [map_pow,expand_X,← pow_mul,map_sub] using map_dvd (expand K b) hd

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K[X]} {G : Matrix ι ι K} {r s : ι → ℕ}
    (h : ∀ i j, At (r i+s j) (A i j) (G i j)) :
    At ((∑ i, r i)+(∑ j, s j)) A.det G.det := by
  choose W hw he using h
  let H := Matrix.of fun i j => X^(s j)*W i j
  have e : A = Matrix.of fun i j => X^(r i)*H i j := by
    apply Matrix.ext
    intro i j
    rw [hw,pow_add,mul_assoc]
    rfl
  refine ⟨(Matrix.of W).det,?_,?_⟩
  · rw [e,det_mul_column,show H = Matrix.of (fun i j => X^(s j)*(Matrix.of W) i j) from rfl,
      det_mul_row,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,pow_add,mul_assoc]
  change evalRingHom 0 (Matrix.of W).det = _
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => he i j)

end At

end J2.Minors

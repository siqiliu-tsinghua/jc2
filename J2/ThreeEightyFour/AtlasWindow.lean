module

public import J2.ThreeEightyFour.AtlasDual
public import J2.Check.Strips

/-! # Reading the projected equations from tables -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Check.Box

variable {K : Type*} [Field K] {A B P Q D E T F a b : K[X]} {q n i : ℕ} {c : K}

/-- A coefficient window of the multiplier selects exactly one coefficient. -/
def Window (l : List ℕ) (lo hi i : ℕ) : Bool :=
  (List.range (hi+1)).all fun j =>
    decide (j < lo) || (l[37-j]?.getD 0 == if j = i then 1 else 0)

theorem selectCoeff {k : K} {l : List ℕ} {lo hi i n : ℕ} (w : Window l lo hi i = true)
    (ii : i ≤ 37) (h : P.natDegree ≤ hi)
    (h0 : ∀ j < lo, P.coeff j = 0) :
    (poly k (n+1) l*P).coeff 37 = P.coeff i := by
  rw [coeff_mul,Finset.sum_eq_single (37-i,i)]
  · by_cases hi₁ : hi < i
    · rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt hi₁),mul_zero]
    by_cases hi₂ : i < lo
    · rw [h0 i hi₂,mul_zero]
    have hi₃ := List.all_eq_true.mp w i (List.mem_range.mpr (by omega))
    simp only [hi₂,decide_false,Bool.false_or,beq_iff_eq,ite_true] at hi₃
    rw [poly_coeff,hi₃,scalar_one,one_mul]
  · rintro ⟨u,v⟩ ha hb
    have hv : u+v = 37 := Finset.mem_antidiagonal.mp ha
    change _ * P.coeff v = 0
    by_cases h₁ : hi < v
    · rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt h₁),mul_zero]
    by_cases h₂ : v < lo
    · rw [h0 v h₂,mul_zero]
    have he : v ≠ i := by rintro rfl; exact hb (Prod.ext (by dsimp; omega) rfl)
    have h₃ := List.all_eq_true.mp w v (List.mem_range.mpr (by omega))
    simp only [h₂,decide_false,Bool.false_or,beq_iff_eq,ite_eq_right he] at h₃
    change (poly k (n+1) l).coeff u * _ = 0
    rw [poly_coeff,show u = 37-v by omega,h₃,scalar_zero,zero_mul]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (show 37-i+i = 37 by omega))).elim

theorem Lower.read {k : K} {l r : List ℕ} {i j n : ℕ}
    (h : Lower q A D P T F) (d : Dual a b)
    (ht : leftRow a b A D = poly k (n+1) l)
    (hf : rightRow b A = poly k (n+1) r)
    (wt : Window l 1 16 i = true) (wf : Window r 0 (q+16) j = true)
    (hi : i ≤ 37) (hj : j ≤ 37) :
    T.coeff i+F.coeff j+quadratic a b A D P P = 0 := by
  have h1 := h.project d
  rw [ht,hf,selectCoeff wt hi h.dt,selectCoeff wf hj h.df] at h1
  · exact h1
  · intro n hn
    omega
  · intro n hn
    rw [show n = 0 by omega,h.t₀]

end J2.ThreeEightyFour.Atlas

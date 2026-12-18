module

public import J2.Seven360.Fourth.Probe

/-! # The last two pairs of moments determine the endpoint jets -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


theorem read_one (R : K[X]) (z : K) :
    pairBase z ∣ R-(X*C (Diagonal.read (pairBase z) R)+C (Diagonal.read (pairBase z) (X*R))) := by
  have ht := Diagonal.read_step (base_monic z) (n := 1) (base_degree z) R
  have he := congrArg (fun p : K[X] => p.coeff 1) ht
  have hh : (pairBase z).coeff 1 = 0 := by simp only [pairBase,coeff_sub,coeff_X_pow,coeff_C];norm_num
  simp only [coeff_add,coeff_C_mul,hh,mul_zero,add_zero] at he
  change (X*(R %ₘ pairBase z)).coeff (0+1) = _ at he
  rw [coeff_X_mul] at he
  have hd := Diagonal.low_rem (base_monic z) (n := 1) (base_degree z) R
  have hc : R %ₘ pairBase z = C ((R %ₘ pairBase z).coeff 0)+C ((R %ₘ pairBase z).coeff 1)*X := by
    simpa [Finset.sum_range_succ] using (R %ₘ pairBase z).as_sum_range_C_mul_X_pow' (n := 2) (by omega)
  unfold Diagonal.read
  rw [base_degree,show 2-1 = 1 from rfl,← he,add_comm,mul_comm X,← hc,← neg_sub,dvd_neg]
  exact dvd_modByMonic_sub ..

theorem read_add (hm : T.Monic) (hl : A.natDegree < T.natDegree-1) (B : K[X]) :
    Diagonal.read T (A+B) = Diagonal.read T B := by
  have hd : (A+B %ₘ T).natDegree < T.natDegree := by
    have hv := Diagonal.mod_degree hm (by omega) B
    compute_degree;omega
  have he : T ∣ A+B-(A+B %ₘ T) := by
    rw [add_sub_add_left_eq_sub,← neg_sub,dvd_neg];exact dvd_modByMonic_sub ..
  rw [Diagonal.read,Diagonal.read,Diagonal.mod_unique hm hd he,coeff_add,
    coeff_eq_zero_of_natDegree_lt hl,zero_add]

theorem read_twice (R : K[X]) (z : K) :
    pairBase z^2 ∣ R-((X*C (Diagonal.read (pairBase z) R)+C (Diagonal.read (pairBase z) (X*R)))+
      pairBase z*(X*C (Diagonal.read (pairBase z^2) R)+C (Diagonal.read (pairBase z^2) (X*R)))) := by
  let A := X*C (Diagonal.read (pairBase z) R)+C (Diagonal.read (pairBase z) (X*R))
  have ha : A.natDegree ≤ 1 := by unfold A;compute_degree!
  obtain ⟨P,hP⟩ := read_one R z
  have hv : R = A+pairBase z*P := by unfold A;linear_combination hP
  have hh := base_monic z
  have hm := base_degree z
  have e₀ : Diagonal.read (pairBase z^2) R = Diagonal.read (pairBase z) P := by
    rw [hv,read_add (hh.pow _) (by rw [base_count];omega),sq]
    exact Diagonal.read_mul hh (by omega) hh _
  have e₁ : Diagonal.read (pairBase z^2) (X*R) = Diagonal.read (pairBase z) (X*P) := by
    rw [hv,mul_add,read_add (hh.pow _) (by rw [base_count]; compute_degree;omega),sq,
      mul_left_comm X]
    exact Diagonal.read_mul hh (by omega) hh _
  rw [e₀,e₁,← sub_sub, hP,← mul_sub,sq]
  exact mul_dvd_mul (dvd_refl _) (read_one P z)

end Fourth

end J2.Seven360

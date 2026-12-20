module

public import J2.TriplePair392.Shape
public import J2.TriplePair392.Cells
public import J2.TwoRoots.Binary

/-! # Homogeneous columns in the two linear factors -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open Polynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted

def star (K : Type*) [Field K] (m n : ℕ) : Polynomial K :=
  (X+1)^m * (X-1)^n

theorem star_mul (K : Type*) [Field K] (m n r s : ℕ) :
    star K m n * star K r s = star K (m+r) (n+s) := by
  unfold star
  rw [pow_add,pow_add]
  ring

theorem star_diag (K : Type*) [Field K] (m : ℕ) :
    star K m m = quad K ^ m := by
  rw [star,← mul_pow,show (X+1)*(X-1) = quad K by unfold quad; ring]

theorem star_deg (K : Type*) [Field K] (m n : ℕ) :
    (star K m n).natDegree = m+n := by
  have hp : (X+(1:Polynomial K)).natDegree = 1 := by simp
  have hm : (X-(1:Polynomial K)).natDegree = 1 := by simpa using natDegree_X_sub_C (1:K)
  rw [star,natDegree_mul (pow_ne_zero _ (by intro h; rw [h,natDegree_zero] at hp; contradiction))
    (pow_ne_zero _ (by intro h; rw [h,natDegree_zero] at hm; contradiction)),natDegree_pow,
    natDegree_pow,hp,hm,mul_one,mul_one]

variable [CharZero K]

theorem expand_star (hf : f.natDegree ≤ n) :
    ∃ p : ℕ → K, f = ∑ k ∈ Finset.range (n+1), C (p k)*star K k (n-k) := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => f.coeff 0,?_⟩
    simpa [star] using eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)
  | succ n ih =>
    let a := f.eval (-1) / (-2)^(n+1)
    have hd : (X+1) ∣ f-C a*(X-1)^(n+1) := by
      rw [show X+1 = X-C (-1:K) by simp]
      apply dvd_iff_isRoot.mpr
      simp only [IsRoot,eval_sub,eval_mul,eval_pow,eval_X,eval_one,eval_C]
      rw [show (-1:K)-1 = -2 by ring,show a * (-2)^(n+1) = f.eval (-1) from
        div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num)),sub_self]
    obtain ⟨g,hg⟩ := hd
    have he : (f-C a*(X-1)^(n+1)).natDegree ≤ n+1 := by
      refine (natDegree_sub_le _ _).trans (max_le hf ?_)
      refine (natDegree_C_mul_le ..).trans ?_
      have hm : (X-(1:Polynomial K)).natDegree = 1 := by simpa using natDegree_X_sub_C (1:K)
      rw [natDegree_pow,hm,mul_one]
    have hb : g.natDegree ≤ n := by
      by_cases hz : g = 0
      · simp [hz]
      have hp : (X+(1:Polynomial K)).natDegree = 1 := by simp
      rw [hg,natDegree_mul (by intro h; rw [h,natDegree_zero] at hp; contradiction) hz,hp] at he
      omega
    obtain ⟨q,hq⟩ := ih hb
    let p := Nat.rec (motive := fun _ => K) a (fun i _ => q i)
    refine ⟨p,?_⟩
    rw [Finset.sum_range_succ',eq_add_of_sub_eq hg,hq,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [star,star,Nat.succ_sub_succ_eq_sub,pow_succ]
      change _ = C (q k)*_
      ring
    · simp [p,star]

end J2.TriplePair392

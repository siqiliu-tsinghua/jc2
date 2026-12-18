module

public import J2.Twenty345.Circular.Spots
public import J2.Twenty345.Exterior.Rows

/-! # The border coefficient and the two terms used in the third variation -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Circular
open Polynomial Poles ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {m : K → ℕ}
    {f A U L T G : K[X]} {u c v b l g₀ k z w s₀ : K}
variable {P Q R : Plane K} {a : K → K} {J : K}
variable {α : K} {o : Reverse.Bud K}

private theorem seventh (b l : K) :
    (((X+C b)^3*(X+C l))^2).coeff 7 = 2*(3*b+l) := by
  have hb := monic_X_add_C b
  have hl := monic_X_add_C l
  have hd : (((X+C b)^3*(X+C l))^2).natDegree = 8 := by
    rw [natDegree_pow,(hb.pow 3).natDegree_mul hl,natDegree_pow]
    simp
  have he := nextCoeff_of_natDegree_pos (show 0 < (((X+C b)^3*(X+C l))^2).natDegree by omega)
  rw [hd,((hb.pow 3).mul hl).nextCoeff_pow,(hb.pow 3).nextCoeff_mul hl,
    hb.nextCoeff_pow,nextCoeff_X_add_C,nextCoeff_X_add_C] at he
  simpa [nsmul_eq_mul,mul_add] using he.symm

theorem border35 (h : Input P Q R f J)
    (hf : f.comp (X+C s₀) = (X^5+C b)^3*(X^5+C (α*b))) :
    ((border P).comp (X+C s₀)).coeff 35 = 2*(3+α)*b := by
  rw [h.first,pow_comp,hf]
  have he : ((X^5+C b)^3*(X^5+C (α*b)))^2 =
      Polynomial.expand K 5 (((X+C b)^3*(X+C (α*b)))^2) := by
    simp only [map_pow (Polynomial.expand K 5),map_add (Polynomial.expand K 5),
      map_mul (Polynomial.expand K 5),expand_X,expand_C]
  rw [he,show 35 = 7*5 by decide,coeff_expand_mul (by decide),seventh]
  ring

theorem third_degree (hl : Level (dir 2 3) P 40) : (coeffX P 3).natDegree ≤ 38 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeffX_coeff]
  by_contra hn
  have := hl _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,dir_one,idx_left,idx_right] at this
  omega

theorem rows [CharZero K] (h : Input P Q R f J) (hl : Level (dir 2 3) P 40)
    (ho : Reverse.Pair (Reverse.exterior P) o) (hb : o.b = 0) (he : o.e = 0) (hg : o.g = 0)
    (hf : f.comp (X+C o.s) = (X^5+C b)^3*(X^5+C (α*b))) :
    (coeffX P 3).natDegree ≤ 38 ∧
    ((coeffX P 3).comp (X+C o.s)).coeff 38 = -20*o.d^2 ∧
    ((coeffX P 3).comp (X+C o.s)).coeff 33 = -34*o.d^2*((3+α)*b) := by
  obtain ⟨h₁,h₂⟩ := Reverse.exterior_rows h.table.monic hl ho hb he hg
  refine ⟨third_degree hl,h₁,?_⟩
  rw [h₂,border35 h hf]
  ring

end J2.Twenty345.Circular

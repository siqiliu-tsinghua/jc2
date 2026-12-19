module

public import J2.ThreeEightyFour.QuinticOdd

/-! # The two truncated fifth powers on the first odd row -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

omit [IsAlgClosed K] [CharZero K]

theorem Root.rows (ht : Root b P T) (n : ℕ) :
    GD.Agree (depth b n) (coeffX (P^b) n) (coeffX (T^5) n) := by
  apply GD.Agree.of_coeff
  intro i hi
  apply sub_eq_zero.mp
  rw [coeffX_coeff,coeffX_coeff]
  have he := ht.mask (show 3*i < n+8*(b+1) by unfold depth at hi; omega)
  simpa only [entry,MvPolynomial.coeff_sub] using he

theorem Root.degree (ht : Root b P T) (n : ℕ) :
    (coeffX T n).natDegree ≤ 3*b := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeffX_coeff,ht.small hi]

theorem Root.initial (ht : Root b P T) :
    GD.Agree (depth b 0) (border T^5) (border P^b) := by
  simpa only [coeffX_zero,map_pow] using (ht.rows 0).symm

theorem Root.top (ht : Root b P T) : (border T).coeff 0 = 1 := by
  rw [border_coeff]
  exact ht.unit

theorem Slots.range (h : Slots b P) (n : ℕ) : Range b n (coeffX P n) :=
  fun _ hi => h (by rwa [coeffX_coeff] at hi)

section
variable [CharZero K]

theorem Root.odd (ht : Root b P T) (hb : b ≤ 2) (hp : OddGap P n) :
    OddGap T n := by
  intro i hi ho
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hx : OddGap T i := fun j hj h => ih j hj (hj.trans hi) h
    have hz := (ht.rows i).symm
    rw [hx.power ho,(hp.pow b) i hi ho] at hz
    have hd : X^(depth b i) ∣ coeffX T i := by
      apply (GD.xpow_cancel (f := (↑(5:ℕ) : K[X])*border T^(5-1)) ?_).mp
      · simpa only [GD.Agree,sub_zero] using hz
      · rw [eval_mul,eval_pow,← coeff_zero_eq_eval_zero (p := border T),ht.top]
        norm_num
    ext j
    rw [coeff_zero]
    by_cases hj : 3*b < j
    · rw [coeffX_coeff,ht.small hj]
    · exact (X_pow_dvd_iff.mp hd) _ (by unfold depth; omega)

theorem Root.layer (ht : Root b P T) (hb : b ≤ 2) (hp : OddGap P n) (ho : n%2 = 1) :
    GD.Agree (depth b n) ((b:K[X]) * border P^(b-1)*coeffX P n)
      (5*border T^4*coeffX T n) := by
  have he := ht.rows n
  rw [hp.power ho,(ht.odd hb hp).power ho] at he
  simpa using he

end

end J2.ThreeEightyFour.Quintic

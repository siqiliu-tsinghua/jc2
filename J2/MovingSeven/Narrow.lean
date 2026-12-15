module

public import J2.MovingSeven.Width
public import J2.MovingSeven.System
public import J2.TwoTwentyEight.Squares

/-! # Passing back to the bounded two-center problem -/

@[expose] public section
noncomputable section
namespace J2.MovingSeven
open Polynomial Residue Moment TwoTwentyEight

variable {K : Type*} [Field K]

/-- Once the leading coefficient vanishes the variance bound also
reduces the second row. Both endpoint jets survive without change. -/
theorem narrow [CharP K 5189] (c : Candidate K true) (hz : c.D.coeff 7 = 0) : False := by
  have hd : c.D.natDegree ≤ 6 := Nat.le_of_lt_succ
    (GD.degree_drop c.data.dd hz (by decide))
  have hc : (16:K) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]
    decide
  have hv : (16*c.E-7*c.D^2).natDegree ≤ 4 := c.data.cases.2.1
  have he : c.E.natDegree ≤ 12 := by
    have hh : (7*c.D^2).natDegree ≤ 12 := by
      rw [← map_ofNat (C : K →+* Polynomial K)]
      apply (natDegree_C_mul_le ..).trans
      rw [natDegree_pow]
      omega
    have hu := natDegree_add_le_of_degree_le (hv.trans (by decide : 4 ≤ 12)) hh
    rw [sub_add_cancel,← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul hc] at hu
    exact hu
  let t := c.data
  let q : Candidate K false := ⟨c.i,c.j,c.r,c.d,c.u,c.v,c.w,c.t,c.U,c.V,c.D,c.E,
    c.eqn,c.survives,t.ud,t.vd,hd,he,t.first,t.second,t.remainder,t.left,t.right,
    Constraints.full c.data.cases.1 hv⟩
  exact q.impossible

theorem Upper.eliminate [CharZero K] [IsAlgClosed K] {P Q : Plane K}
    {f : Polynomial K} {J z : K} (h : Upper P Q f J z)
    (cert : ∀ i j, ∃ l, check i j l = true) : False := by
  obtain ⟨A,hA,⟨c⟩⟩ := h.toSevens.finite h.criteria
  exact narrow c (seventh_zero c cert)

end J2.MovingSeven

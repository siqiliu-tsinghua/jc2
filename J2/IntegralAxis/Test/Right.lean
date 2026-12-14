module

public import J2.IntegralAxis.Test.Left

/-! # Checking the fractional power recurrence out to the angular gaps -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis.Test
open Polynomial Check.Lanes

variable {K : Type*} [Field K] {p k i n j : ℕ} {s u a b c : K}
    {f g φ ψ : Polynomial K} {e : Form.Env K} {Q : ℕ → Form}
variable {R : Rule} {D : Table}

theorem theta_gap (h : Root k f g φ) : X^(7*k-1) ∣ GD.theta 4 3 f g := by
  have ht : GD.Agree (7*k-1) (GD.theta 4 3 f g) (GD.theta 4 3 (φ^3) (φ^4)) :=
    ((GD.Agree.refl _).mul (h.cube.radial.mul h.fourth)).sub
      ((GD.Agree.refl _).mul (h.cube.mul h.fourth.radial))
  apply ht.dvd
  rw [show GD.theta 4 3 (φ^3) (φ^4) = 0 by
    rw [GD.theta_eq,derivative_pow,derivative_pow]
    norm_num [map_ofNat]; ring]
  exact dvd_zero _

def right (D : Table) (i : ℕ) : Form := if i = 0 then 1 else .code (D.right i)

def jetRow (R : Rule) (D : Table) (i : ℕ) :=
  Form.total (fun j => Form.int (7*((j:ℤ)+1)-3*i)*left R D (j+1)*right D (i-(j+1))) i -
    Form.int (3*i)*right D i

def checkRight (p : ℕ) (R : Rule) (D : Table) (q : ℕ) :=
  batch p q (fun i => jetRow R D (i+1))

variable [CharP K p]

theorem Assigned.right (h : Assigned R e c f g φ) (v : Valid R p)
    (hd : checkRoot p R D = true) (ht : checkLeft p R D = true)
    {q : ℕ} (hq : q < 7*R.k-1) (hr : checkRight p R D q = true) (i : ℕ) (hi : i ≤ q) :
    (right D i).eval e = g.coeff i := by
  have hk := v.big
  have hp := v.char
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · subst i
      simp [Test.right,Form.eval_ofNat e 1,h.model.g0 (by omega)]
    have hl := batch_ok e v hr (by omega : i-1 < q)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i),jetRow,Form.eval_sub,Form.eval_total,Form.eval_mul,
      Form.eval_int] at hl
    have hf : f.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero,h.model.f0 (by omega)]
    have he := X_pow_dvd_iff.mp (theta_gap h.toInstance.model.toRoot) i (by omega)
    rw [GD.theta_recurrence 4 3 g hf] at he
    have hh : (∑ j ∈ Finset.range i, Form.eval e (Form.int (7*((j:ℤ)+1)-3*i)*
        Test.left R D (j+1)*Test.right D (i-(j+1)))) =
        ∑ j ∈ Finset.range i, ((4+3:K)*(j+1)-3*i)*f.coeff (j+1)*g.coeff (i-(j+1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [Form.eval_mul,Form.eval_mul,Form.eval_int,h.left v hd ht,
        ih (i-(j+1)) (by omega) (by omega)]
      push_cast
      ring
    rw [hh] at hl
    have hn : (3:K)*(i:K) ≠ 0 := by
      apply mul_ne_zero _ (Good.natCast_nonzero (p := p) (by omega) (by omega))
      exact_mod_cast Good.natCast_nonzero (K := K) (p := p) (by decide : 0 < 3) (by omega)
    apply mul_left_cancel₀ hn
    push_cast at hl he
    linear_combination he-hl

end J2.IntegralAxis.Test

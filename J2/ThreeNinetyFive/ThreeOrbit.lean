module

public import J2.Poles.DirectOrbit
import J2.OneSeventyFive.Triple

/-! # Three moments on the single orbit of triple roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track3 (g : Routed P Q H z 5 7 40 16 40 16 8 3 8 5 3 ⟨40,8,[]⟩) : False := by
  have e : Direct.Grid 5 7 8 5 3 13 5 1 5 4 427 26 := by
    constructor <;> decide +kernel
  have w : Direct.Window 5 7 8 5 16 11 5 4 427 26 1 3 := by
    constructor <;> decide
  obtain ⟨J,p,h⟩ := Direct.witness_at g.toBranch rfl e w (by decide) (by decide) (by decide +kernel)
  have hc : ((Sieve.Edge.mk 40 16 8 3 8 5 3).corners 5 7).all
      (fun a => decide (a.2.sum ≤ 3+2)) = true := by decide +kernel
  obtain ⟨_,ho⟩ := Cover.other_orbits g.toBranch (l:=2) (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp hc a ha))
  refine h.orbit (by decide) (by decide) (z:=z^8) ?_ ?_
  · intro x hx
    by_contra hn
    have hh := ho x hn
    rw [hx] at hh
    omega
  intro x hx hv
  have h₀ := h.point x hx
  rw [hv] at h₀
  obtain ⟨A,B,f,g,L,he,ht,hl,hh⟩ := h₀.vanish (q:=7) (j₀:=3) (a₀:=2) h.jn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hn : f.coeff 1 ≠ 0 := by
    intro hf
    apply OneSeventyFive.needs_ten he ht.unit (by norm_num [h.jn])
    have ha := congrArg (fun p : K[X] => p.coeff (1*5)) ht.small.eqn
    rw [coeff_reflect,revAt_le (by decide),coeff_C_mul,coeff_expand_mul (by decide),hf,mul_zero] at ha
    exact ha
  have l0 : L.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
  have l1 := hl.recurrence 1 (by decide)
  have l2 := hl.recurrence 2 (by decide)
  norm_num [Finset.sum_range_succ,l0,hh] at l1 l2
  have hb : f.coeff 2 = f.coeff 1^2/5 := by linear_combination -l2/6 + f.coeff 1*l1/15
  have hf := ht.small.low
  have hg := ht.large.low
  have e0 : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,ht.jet.value]
  have f4 := coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < 4)
  have f5 := coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < 5)
  have f6 := coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < 6)
  have g5 := coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 5)
  have g6 := coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 6)
  have e1 := ht.jet.recurrence 1 (by decide)
  have e2 := ht.jet.recurrence 2 (by decide)
  have e3 := ht.jet.recurrence 3 (by decide)
  have e4 := ht.jet.recurrence 4 (by decide)
  have e5 := ht.jet.recurrence 5 (by decide)
  have e6 := ht.jet.recurrence 6 (by decide)
  norm_num [Finset.sum_range_succ,e0,f4,f5,f6,g5,g6,hb] at e1 e2 e3 e4 e5 e6
  have h₁ : g.coeff 1 = 7*f.coeff 1/5 := by linear_combination e1/5
  rw [h₁] at e2 e3 e4
  have h₂ : g.coeff 2 = 14*f.coeff 1^2/25 := by linear_combination e2/10
  rw [h₂] at e3 e4 e5
  have h₃ : g.coeff 3 = 7*(f.coeff 1^3+25*f.coeff 3)/125 := by linear_combination e3/15
  rw [h₃] at e4 e5 e6
  have h₄ : g.coeff 4 = 14*f.coeff 1*f.coeff 3/25 := by linear_combination e4/20
  rw [h₄] at e5 e6
  have ha : f.coeff 3 = -f.coeff 1^3/125 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination 5*e5/7
  rw [ha] at e6
  apply pow_ne_zero 6 hn
  linear_combination -156250*e6/504

end J2.ThreeNinetyFive

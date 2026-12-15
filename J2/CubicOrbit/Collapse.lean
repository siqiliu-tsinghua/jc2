module

public import J2.CubicOrbit.Null

/-! # The reduced truncation has only the zero family -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

open J2.Dense OuterFour.Encoded
namespace Data

variable {K : Type*} [Field K] {x : K} {E : Term.Env K}

variable {u N V M : K[X]} {k t b d w : K}

abbrev Solution (x : K) (u N V M : K[X]) (k t b d w : K) :=
  Truncation (main x) u (rest x V) N M t k (val x rate) (val x accel) b (val x third) d w

theorem Values.initial (h : Values E u N V M k t b d w)
    (g : Solution E.x u N V M k t b d w) : Term.Holds E linearSystem := by
  refine linear_eq (profile_view E) h.lin h.first (degree E.x) g.du g.one g.test.small ?_
  rw [Term.eval_lit,Term.eval_lit,Term.eval_lit,Term.eval_input _ (by decide),
    Term.eval_input _ (by decide),Term.eval_input _ (by decide),h.rateB,h.rateD,h.scale]
  exact g.test.first

variable [CharP K 61]

theorem Values.next (h : Values E u N V M k t b d w) (hx : val E.x modulus = 0)
    (g : Solution E.x u N V M k t b d w) : Term.Holds E quadSystem := by
  have hr := recovery E hx (h.initial g)
  have hu : View E solved u := by
    intro i
    rw [solved]
    split
    next hi =>
      rw [← hr _ (by omega),← h.lin i,Sequence.slots,ite_eq_left hi,Nat.zero_add,
        Term.eval_input E (by omega)]
    next hi => rw [Term.eval_ofNat,Nat.cast_zero,coeff_eq_zero_of_natDegree_lt (g.du.trans_lt (by omega))]
  have hv : View E correction (rest E.x V) :=
    ((View.away E 2).prod (seed_view E)).prod h.other
  refine quadratic_eq (profile_view E) hu hv h.second (t := t) ?_ (degree E.x)
    g.du g.dv g.two g.dispersion ?_
  · rw [Term.eval_input _ (by decide),h.square]
  rw [Term.eval_lit,Term.eval_lit,Term.eval_lit,← hr 8 (by decide),← hr 9 (by decide),
    Term.eval_input _ (by decide),Term.eval_input _ (by decide),h.rateB,h.rateD,h.scale,h.shape]
  exact g.test.second

theorem Values.collapse (h : Values E u N V M k t b d w) (hx : val E.x modulus = 0)
    (g : Solution E.x u N V M k t b d w) :
    k = 0 ∧ t = 0 ∧ b = 0 ∧ d = 0 ∧ u = 0 ∧ N = 0 ∧ V = 0 ∧ M = 0 := by
  obtain ⟨ht,he⟩ := variables_zero hx (h.initial g) (h.next hx g) (by rw [h.shape]; exact g.test.angle)
  have hk : k = 0 := h.scale.symm.trans (he 19 (by decide))
  have ht' : t = 0 := sq_eq_zero_iff.mp (h.square.symm.trans ht)
  have hb : b = 0 := h.rateB.symm.trans (he 8 (by decide))
  have hd : d = 0 := h.rateD.symm.trans (he 9 (by decide))
  have hu : u = 0 := by
    ext i
    rw [← h.lin i,Sequence.slots,coeff_zero]
    split
    · rw [Term.eval_input E (by omega),he _ (by omega)]
    rw [Term.eval_ofNat,Nat.cast_zero]
  have hn : N = 0 := by
    ext i
    rw [← h.first i,Sequence.slots,coeff_zero]
    split
    · rw [Term.eval_input E (by omega),he _ (by omega)]
    rw [Term.eval_ofNat,Nat.cast_zero]
  refine ⟨hk,ht',hb,hd,hu,hn,?_⟩
  rw [hu,hk,ht',hb,hd] at g
  obtain ⟨h₀,h₁,_⟩ := baseline hx
  have hv := correction_zero (V := V) (full E.x) rfl rfl h₀ g.dispersion g.test.second
  refine ⟨hv,primitive_zero (f := main E.x) ?_ g.dm ?_⟩
  · simpa [coeff_zero_eq_eval_zero,main,cubic] using h₁
  simpa only [rest,hv,mul_zero] using g.two

theorem collapse (hx : val x modulus = 0) (g : Solution x u N V M k t b d w)
    (dv : V.natDegree ≤ 10) :
    k = 0 ∧ t = 0 ∧ b = 0 ∧ d = 0 ∧ u = 0 ∧ N = 0 ∧ V = 0 ∧ M = 0 :=
  (values x g.du g.dn dv g.dm k t b d w).collapse hx g

end Data

end J2.CubicOrbit

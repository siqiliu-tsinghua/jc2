module

public import J2.CubicOrbit.Contraction
public import J2.CubicOrbit.Vanishing
public import J2.OuterFour.Truncation

/-! # Collapse of the first-order coordinates and the dispersion parameter -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

open J2.Dense OuterFour.Encoded
namespace Data

variable {K : Type*} [Field K] {x : K} {E : Term.Env K}

variable {u N V M : K[X]} {k t b d w : K}

theorem full (x : K) : (cubic x).natDegree = 3 := by
  apply le_antisymm (cubic_degree x)
  exact le_natDegree_of_ne_zero (by norm_num [cubic,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X])

def coordinates (x : K) (u N V M : K[X]) (k t b d w : K) : Term.Env K :=
  ⟨x,fun i =>
    if i < 8 then u.coeff i else if i = 8 then b else if i = 9 then d
    else if i < 19 then N.coeff (i-10) else if i = 19 then k
    else if i < 45 then M.coeff (i-20) else if i < 56 then V.coeff (i-45)
    else if i = 56 then t^2 else w⟩

def rest (x : K) (V : K[X]) := (X-1)^2*cubic x*V

structure Values (E : Term.Env K) (u N V M : K[X]) (k t b d w : K) : Prop where
  lin : View E (.slots 0 7) u
  first : View E (.slots 10 8) N
  second : View E (.slots 20 24) M
  other : View E (.slots 45 10) V
  rateB : E.z 8 = b
  rateD : E.z 9 = d
  scale : E.z 19 = k
  square : E.z 56 = t^2
  shape : E.z 57 = w

theorem values (x : K) (du : u.natDegree ≤ 7) (dn : N.natDegree ≤ 8)
    (dv : V.natDegree ≤ 10) (dm : M.natDegree ≤ 24) (k t b d w : K) :
    Values (coordinates x u N V M k t b d w) u N V M k t b d w := by
  refine ⟨View.slots du (by decide) ?_,View.slots dn (by decide) ?_,
    View.slots dm (by decide) ?_,View.slots dv (by decide) ?_,rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    intro i hi
    simp only [coordinates]
    split_ifs <;> first | omega | (congr 1; omega)

theorem param_zero (hx : E.z 6 = 0) (hy : E.z 7 = 0) (hk : E.z 19 = 0)
    (i : ℕ) (hi : i < 20) : Term.eval E (param i) = 0 := by
  interval_cases i <;>
    simp only [param,Term.eval_add,Term.eval_mul,Term.eval_input E (by decide : 6 < 512),
      Term.eval_input E (by decide : 7 < 512),Term.eval_input E (by decide : 19 < 512),
      hx,hy,hk,mul_zero,add_zero]

variable [CharP K 61]

theorem variables_zero (hx : val E.x modulus = 0)
    (hl : Term.Holds E linearSystem) (hq : Term.Holds E quadSystem)
    (hw : quartic (E.z 57) = 0) :
    E.z 56 = 0 ∧ ∀ i < 20, E.z i = 0 := by
  have h := recover_quad E hx hq
  have hk := scale_zero hx h hw
  have hu (i : ℕ) (hi : i < 4) : Term.eval E (pivot (36+i)) = 0 := by
    have hp := h i hi
    rwa [relation,Term.eval_sub,valueAt,Term.eval_mul,Term.eval_input _ (by decide : 19 < 512),
      hk,mul_zero,sub_zero] at hp
  have hl₀ (i : ℕ) (hi : i < 20) := recovery E hx hl i hi
  have h₀ := hu 0 (by decide)
  have h₁ := hu 1 (by decide)
  have h₃ := hu 3 (by decide)
  change Term.eval E (.input 56) = 0 at h₀
  change Term.eval E (Term.input 6*Term.input 6) = 0 at h₁
  change Term.eval E (Term.input 7*Term.input 7) = 0 at h₃
  rw [Term.eval_input _ (by decide)] at h₀
  rw [Term.eval_mul,Term.eval_input _ (by decide),mul_self_eq_zero] at h₁ h₃
  exact ⟨h₀,fun i hi => (hl₀ i hi).trans (param_zero h₁ h₃ hk i hi)⟩

end Data

end J2.CubicOrbit

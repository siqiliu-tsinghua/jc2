module

public import J2.LongSeventeen.Normalize

/-! # Normalization at the marked root of the three factors of the clock -/

@[expose] public section
noncomputable section
namespace J2.TallSeventeen
open Polynomial

variable {K : Type*} [Field K] {D B G : K[X]} {d b g : ℕ}

structure Reduced (d b g : ℕ) (D B G : K[X]) : Prop where
  dd : D.natDegree = d
  db : B.natDegree = b
  dg : G.natDegree = g
  di : D.coeff 0 = 1
  bi : B.coeff 0 = 1
  gi : G.coeff 0 = 1
  eqn : ∃ c, LongSeventeen.op D B G = C c
  first : (D^2*B).coeff 1 = 0
  second : (D^2*B).coeff 2 = 0

def unitPart (f : K[X]) := C (f.coeff 0)⁻¹*f

theorem unitPart_degree (hd : D.coeff 0 ≠ 0) : (unitPart D).natDegree = D.natDegree :=
  natDegree_C_mul (inv_ne_zero hd)

theorem unitPart_low (hd : D.coeff 0 ≠ 0) : (unitPart D).coeff 0 = 1 := by
  rw [unitPart,coeff_C_mul,inv_mul_cancel₀ hd]

theorem unitPart_zero {i : ℕ} (h : (D^2*B).coeff i = 0) :
    ((unitPart D)^2*unitPart B).coeff i = 0 := by
  rw [unitPart,unitPart,show (C (D.coeff 0)⁻¹*D)^2*(C (B.coeff 0)⁻¹*B) =
    C ((D.coeff 0)⁻¹^2*(B.coeff 0)⁻¹)*(D^2*B) by rw [map_mul,map_pow]; ring,
    coeff_C_mul,h,mul_zero]

theorem normalize (hd : D.coeff 0 ≠ 0) (hb : B.coeff 0 ≠ 0)
    (he : LongSeventeen.op D B G = 1)
    (h₁ : (D^2*B).coeff 1 = 0) (h₂ : (D^2*B).coeff 2 = 0) :
    Reduced D.natDegree B.natDegree G.natDegree (unitPart D) (unitPart B) (unitPart G) := by
  have hg : G.coeff 0 ≠ 0 := by
    intro hz
    have hs := congrArg (eval 0) he
    rw [coeff_zero_eq_eval_zero] at hz
    simp [LongSeventeen.op,GD.radial,hz] at hs
  refine ⟨unitPart_degree hd,unitPart_degree hb,unitPart_degree hg,unitPart_low hd,
    unitPart_low hb,unitPart_low hg,?_,unitPart_zero h₁,unitPart_zero h₂⟩
  unfold unitPart
  rw [LongSeventeen.op_scale,he,mul_one]
  exact ⟨_,rfl⟩

end J2.TallSeventeen

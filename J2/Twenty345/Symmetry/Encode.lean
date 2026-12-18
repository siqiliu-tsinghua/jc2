module

public import J2.Check.Remainder

/-! # A translated quintic and the two complementary factors in its clock -/

@[expose] public section
namespace J2.Twenty345.Symmetry
open Polynomial Check

variable {K : Type*} [Field K]

noncomputable def F (u p q f : K) : K[X] :=
  X*((X+C u)^4+C p*(X+C u)^2+C q)+C f

noncomputable def L (u p q f B : K) : K[X] :=
  X^3*(X+C (2*u))^2+C B*F u p q f

noncomputable def G (u p q f C₀ D : K) : K[X] :=
  X^5*(X+C (2*u))+(C C₀*X+C D)*F u p q f

namespace Elim

/-- The prime labels are u, p, q, f, B, C₀, D in order. -/
structure Params (σ : ℕ → K) (u p q f B C₀ D : K) : Prop where
  hu : value σ 2 = u
  hp : value σ 3 = p
  hq : value σ 5 = q
  hf : value σ 7 = f
  hB : value σ 11 = B
  hC : value σ 13 = C₀
  hD : value σ 17 = D

theorem assign (u p q f B C₀ D : K) : ∃ σ, Params σ u p q f B C₀ D := by
  let σ : ℕ → K := fun n => match n with
    | 2 => u
    | 3 => p
    | 5 => q
    | 7 => f
    | 11 => B
    | 13 => C₀
    | _ => D
  refine ⟨σ,?_⟩
  constructor <;> rw [value_prime σ (by decide)] <;> rfl

def scalar (a : ℕ) : Series := fun i => if i = 0 then [(a,1)] else []
def power (a : ℕ) : Series := fun i => if i = a then [(1,1)] else []

def quintic : Series := .table [
  [(7,1)],
  [(5,1),(2^2*3,1),(2^4,1)],
  [(2*3,2),(2^3,4)],
  [(3,1),(2^2,6)],
  [(2,4)],
  [(1,1)]]

def line : Series := .plus .var ((scalar 2).scalar 2)

def singles : Series :=
  ((power 3).prod (line.pow 2)).plus ((scalar 11).prod quintic)

def extra : Series :=
  ((power 5).prod line).plus ((((scalar 13).prod .var).plus (scalar 17)).prod quintic)

def clock : Series :=
  ((((quintic.deriv.prod singles).prod extra).scalar 7).diff
    ((quintic.prod singles.deriv).prod extra)).diff
    (((quintic.prod singles).prod extra.deriv).scalar 5)

variable {σ : ℕ → K} {u p q f B C₀ D : K}

theorem constant {n : ℕ} {v : K} (h : value σ n = v) : ModelsCoeffs σ (scalar n) (C v) := by
  intro i
  rw [scalar,coeff_C]
  split <;> simp [Check.eval,h]

theorem mon (σ : ℕ → K) (n : ℕ) : ModelsCoeffs σ (power n) (X^n) := by
  intro i
  rw [power,coeff_X_pow]
  split <;> simp [Check.eval,value_one]

theorem Params.quintic_model (h : Params σ u p q f B C₀ D) :
    ModelsCoeffs σ quintic (F u p q f) := by
  unfold quintic
  convert ModelsCoeffs.table σ _ using 1
  simp only [realize,List.length_cons,List.length_nil,Finset.sum_range_succ,
    Finset.sum_range_zero,Series.table,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,Check.eval,value_mul,value_pow,h.hu,h.hp,h.hq,h.hf,value_one,F]
  norm_num [map_ofNat]
  ring

theorem Params.encode (h : Params σ u p q f B C₀ D) :
    ModelsCoeffs σ clock (7*derivative (F u p q f)*L u p q f B*G u p q f C₀ D -
      F u p q f*derivative (L u p q f B)*G u p q f C₀ D -
      5*F u p q f*L u p q f B*derivative (G u p q f C₀ D)) := by
  have hy : ModelsCoeffs σ line (X+C (2*u)) := by
    unfold line
    simpa only [map_mul,map_ofNat,Int.cast_ofNat] using
      (ModelsCoeffs.var σ).plus ((constant h.hu).scalar 2)
  have hf := h.quintic_model
  have hl : ModelsCoeffs σ singles (L u p q f B) :=
    ((mon σ 3).prod (hy.pow 2)).plus ((constant h.hB).prod hf)
  have hg : ModelsCoeffs σ extra (G u p q f C₀ D) :=
    ((mon σ 5).prod hy).plus
      ((((constant h.hC).prod (ModelsCoeffs.var σ)).plus (constant h.hD)).prod hf)
  unfold clock
  simpa only [Int.cast_ofNat,map_ofNat,mul_assoc] using
    ((((hf.deriv.prod hl).prod hg).scalar 7).diff ((hf.prod hl.deriv).prod hg)).diff
      (((hf.prod hl).prod hg.deriv).scalar 5)

end Elim
end J2.Twenty345.Symmetry

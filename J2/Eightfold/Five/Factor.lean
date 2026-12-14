module

public import J2.Eightfold.Five.Identity
public import J2.Eightfold.Factored

/-! # The five-light square condition contradicts the radial equations -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother.Five
open Polynomial Check

variable {K : Type*} [Field K] [CharZero K] {L G : Polynomial K} {d : K}

omit [CharZero K] in
theorem shape_coeff (a d : K) :
    factored 1 (1+C a*X) d =
      1+C (2*a-3)*X^1+C (a^2-6*a+3+d)*X^2+C (-3*a^2+6*a-1+a*d)*X^3+
        C (3*a^2-2*a)*X^4+C (-a^2)*X^5 := by
  simp only [factored,map_add,map_neg,map_one,map_sub,map_mul,map_pow,map_ofNat]
  norm_num
  ring

def coords (G : Polynomial K) (a d : K) : ℕ → K
  | 2 => a
  | 3 => d
  | 5 => G.coeff 1
  | 7 => G.coeff 2
  | 11 => G.coeff 3
  | 13 => G.coeff 4
  | 17 => G.coeff 5
  | 19 => G.coeff 6
  | 23 => -G.coeff 7
  | _ => 0

theorem no_factor (dl : L.natDegree ≤ 1) (hl : L.coeff 0 = 1)
    (h : Chart 5 7 (factored 1 L d) G) : False := by
  let a := L.coeff 1
  have he : L = 1+C a*X := by
    ext i
    match i with
    | 0 => simp [hl]
    | 1 => simp [a,coeff_one]
    | i+2 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < i+2)]
      simp [coeff_one]
  have v := read h
  rw [he,shape_coeff] at v
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_one] at v
  norm_num at v
  apply Factor.impossible (σ := coords G a d)
  refine Factor.pack (a := a) (d := d) ?_ ?_ ?_
  · rw [value_prime _ (by decide : Nat.Prime 2)]; rfl
  · rw [value_prime _ (by decide : Nat.Prime 3)]; rfl
  simp only [value_prime _ (by decide : Nat.Prime 5),
    value_prime _ (by decide : Nat.Prime 7),
    value_prime _ (by decide : Nat.Prime 11),
    value_prime _ (by decide : Nat.Prime 13),
    value_prime _ (by decide : Nat.Prime 17),
    value_prime _ (by decide : Nat.Prime 19),
    value_prime _ (by decide : Nat.Prime 23)]
  rw [neg_mul]
  exact v

end J2.Eightfold.Mother.Five

module

public import J2.ThreeEightyNine.Quartic.Cells
public import J2.Poles.Interpolate

/-! # Reversing the degree-21 clock equation -/

@[expose] public section
namespace J2.ThreeEightyNine.Quartic
open Check.Box Polynomial

variable {K : Type*} [Field K]

noncomputable def monicFour (l x y z : K) : K[X] :=
  C 1 * X^4 + C l * X^3 + C x * X^2 + C y * X^1 + C z * X^0

noncomputable def front (F G : K[X]) :=
  C 13 * X * derivative F * G - F * (G + C 3 * (X * derivative G))

noncomputable def rev (G : K[X]) (j : ℕ) : K :=
  if j ≤ 21 then G.coeff (21-j) else 0

private theorem euler (G : K[X]) (n : ℕ) :
    (X * derivative G).coeff n = n * G.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

private theorem front_add (f g G : K[X]) :
    front (f+g) G = front f G + front g G := by
  unfold front
  rw [map_add]
  ring

private theorem cell (G : K[X]) (a : K) (n j : ℕ) (hn : n ≤ 20) :
    (front (C a * X^j) G).coeff (21-n) =
      (16*(j:K)-64+3*n)*a*rev G (n+j) := by
  have hd : X*derivative (X^j : K[X]) = C (j:K)*X^j := by
    cases j with
    | zero => simp
    | succ j =>
      rw [derivative_X_pow,Nat.add_sub_cancel,pow_succ]
      ring
  have he : front (C a * X^j) G =
      C a * (X^j * (C (13*(j:K)-1) * G - C 3 * (X*derivative G))) := by
    unfold front
    rw [derivative_C_mul,map_sub,map_mul,map_one]
    linear_combination C (13:K) * C a * G * hd
  rw [he,coeff_C_mul,coeff_X_pow_mul',rev]
  split
  next hj =>
    rw [ite_eq_left (by omega : n+j ≤ 21),coeff_sub,coeff_C_mul,coeff_C_mul,euler,
      Nat.cast_sub hj,Nat.cast_sub (by omega : n ≤ 21),Nat.sub_sub]
    push_cast
    ring
  next hj => rw [ite_eq_right (by omega : ¬ n+j ≤ 21),mul_zero,mul_zero]

theorem reverse_front {l x y z c : K} {G : K[X]} (hg : G.Monic) (dg : G.natDegree = 17)
    (h : front (monicFour l x y z) G = C c) :
    Row ⟨x,y,z,0⟩ l (rev G) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [rev,dg] using hg.coeff_natDegree
  · intro n hn
    rw [rev,ite_eq_left (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro n hn
    exact ite_eq_right (by omega)
  intro n hp hn
  have t := congrArg (fun f : K[X] => f.coeff (21-n)) h
  dsimp at t ⊢
  rw [coeff_C_of_ne_zero (by omega)] at t
  simp only [monicFour,front_add,coeff_add,cell G _ n _ hn,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_zero,Nat.add_zero] at t
  linear_combination t

end J2.ThreeEightyNine.Quartic

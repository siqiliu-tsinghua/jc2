module

public import J2.CoupledNines.Points
public import J2.GD.Positive.Theta

/-! # Removal of the four positions in the parent clock -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Poles Residue CoupledNines

namespace Mother

variable {K : Type*} [Field K] {F S M : K[X]} {a b c d p q r x : K} {i j : ℕ}

private theorem reduce (h : Clock 3 5 (F^9*S) (F*S*M) 1) :
    (22*derivative F*S-2*F*derivative S)*M-5*F*S*derivative M = 1 := by
  apply mul_left_cancel₀ h.nz
  have hh := h.eqn
  norm_num [derivative_mul,derivative_pow,map_ofNat] at hh
  linear_combination hh

private def part (M : K[X]) (a b : K) (j : ℕ) :=
  X^j*(C a*M-C b*GD.radial M)

def entry (M : K[X]) (i j : ℕ) (a b : K) :=
  if j ≤ i then (a-b*((i-j:ℕ):K))*M.coeff (i-j) else 0

private theorem read (M : K[X]) (a b : K) (i j : ℕ) :
    (part M a b j).coeff i = entry M i j a b := by
  rw [part,coeff_X_pow_mul',coeff_sub,coeff_C_mul,coeff_C_mul,GD.radial_coeff,
    entry,sub_mul,mul_assoc b]

def row (M : K[X]) (c d : K) (i : ℕ) :=
  entry M i 3 40 5+entry M i 2 (42*c-18) (5*c-5)+
  entry M i 1 (44*d-20*c) (5*d-5*c)+entry M i 0 (-22*d) (-5*d)

private theorem rows (h : Clock 3 5 ((X*(X-1))^9*(X^2+C c*X+C d))
    (X*(X-1)*(X^2+C c*X+C d)*M) 1) (hi : 0 < i) : row M c d i = 0 := by
  have he := reduce h
  have ht : part M 40 5 3+part M (42*c-18) (5*c-5) 2+
      part M (44*d-20*c) (5*d-5*c) 1+part M (-22*d) (-5*d) 0 = 1 := by
    norm_num [derivative_mul,derivative_pow,map_ofNat,part,GD.radial] at he ⊢
    linear_combination he
  have hv := congrArg (fun u : K[X] => u.coeff i) ht
  simpa only [row,coeff_add,read,coeff_one,ite_eq_right hi.ne'] using hv

theorem equations [CharZero K] (h : Orders F 1 p q 9 1) (hf : F.Monic) (hd : F.natDegree = 20)
    (hc : Clock 3 5 F S 1) :
    ∃ M : K[X], M.natDegree = 8 ∧ ∀ i, 0 < i → row M (-(p+q)) (p*q) i = 0 := by
  have hv (w : K) (hw : 0 < F.rootMultiplicity w) : 1 ≤ S.rootMultiplicity w :=
    (rootMultiplicity_pos hc.nonzero).mpr (hc.at_root ((rootMultiplicity_pos hc.nz).mp hw)).1
  obtain ⟨M,he⟩ := h.dvd hc.nonzero (hv _ (by rw [h.zero]; decide))
    (hv _ (by rw [h.other]; decide)) (hv _ (by rw [h.first]; decide))
    (hv _ (by rw [h.second]; decide))
  rw [pow_one,pow_one] at he
  have hn := hc.nonzero
  rw [he] at hn
  have hd' : S.natDegree = 4+M.natDegree := by
    rw [he,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      (monic_X.mul (monic_X_sub_C 1)).natDegree_mul ((monic_X_sub_C p).mul (monic_X_sub_C q)),
      monic_X.natDegree_mul (monic_X_sub_C 1),(monic_X_sub_C p).natDegree_mul (monic_X_sub_C q)]
    simp only [natDegree_X,natDegree_X_sub_C]
  have ht := hc.degree (by omega) (by omega)
  refine ⟨M,by omega,fun i hi => rows ?_ hi⟩
  have hp : (X-C p)*(X-C q) = X^2+C (-(p+q))*X+C (p*q) := by simp; ring
  rw [h.factor hf hd,he,pow_one,hp,map_one] at hc
  exact hc

end Mother

end J2.Twenty375

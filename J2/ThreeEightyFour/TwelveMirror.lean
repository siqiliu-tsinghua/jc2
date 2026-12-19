module

public import J2.ThreeEightyFour.TwelveRigidity
public import J2.Residue.Mirror
import J2.Approx.Nonzero

/-! # The linearized Jacobian of the first difference under reflection -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {D E R : K[X]}

def Matches (P Q : Plane K) (i : ℕ) : Prop :=
  x K^i ∣ P-mirror P ∧ x K^i ∣ Q+mirror Q

structure Terminal (P Q : Plane K) (J : K) : Prop where
  jn : J ≠ 0
  degree : (border P).natDegree = 6
  equation : localJac 2 3 P Q = MvPolynomial.C J
  even : (border P).comp (-X) = border P
  odd : (border Q).comp (-X) = -(border Q)

omit [CharZero K] [IsAlgClosed K] in
theorem Terminal.matches (h : Terminal P Q J) : Matches P Q 1 := by
  rw [Matches,pow_one]
  exact ⟨x_dvd (by rw [map_sub,mirror_border,h.even,sub_self]),
    x_dvd (by rw [map_add,mirror_border,h.odd,add_neg_cancel])⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Terminal.base (h : Terminal P Q J) :
    2*border P*derivative (border Q)-3*derivative (border P)*border Q = C J := by
  have he := congrArg border h.equation
  rw [border_localJac,border_C] at he
  norm_num at he
  linear_combination he

omit [CharZero K] [IsAlgClosed K] in
theorem Terminal.linear (h : Terminal P Q J) (hm : Matches P Q i) :
    Linear i (border P) (border Q) (coeffX (P-mirror P) i) (coeffX (Q+mirror Q) i) := by
  have hj : localJac 2 3 (mirror P) (mirror Q) = -MvPolynomial.C J := by
    have he : localJac 2 3 (mirror P) (mirror Q) = -mirror (localJac 2 3 P Q) := by
      simp [mirror,localJac,radial,pderiv_subst,x,y,map_ofNat]
      ring
    rw [he,h.equation]
    simp [mirror]
  have he : localJac 2 3 (mirror P) (Q+mirror Q) = localJac 3 2 Q (P-mirror P) := by
    rw [localJac_sub,localJac_swap,localJac_swap 3 2 Q,h.equation]
    unfold localJac at *
    simp only [radial,map_add,mul_add] at *
    linear_combination hj
  have hr := congrArg (fun W => coeffX W i) he
  rw [localJac_row _ _ _ hm.2,localJac_row _ _ _ hm.1,mirror_border,h.even] at hr
  unfold Linear
  norm_num at hr
  linear_combination hr

omit [CharZero K] [IsAlgClosed K] in
theorem parity (P Q : Plane K) (i : ℕ) :
    (coeffX (P-mirror P) i).comp (-X) = -C ((-1:K)^i)*coeffX (P-mirror P) i ∧
    (coeffX (Q+mirror Q) i).comp (-X) = C ((-1:K)^i)*coeffX (Q+mirror Q) i := by
  have h (m : ℕ) : ((-1:K)^m)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  constructor <;> ext j <;>
    simp only [show (-X:K[X]) = C (-1)*X by simp,comp_C_mul_X_coeff,neg_mul,coeff_neg,
      coeff_C_mul,coeffX_sub,coeffX_add,coeff_sub,coeff_add,coeffX_coeff,mirror_entry,pow_add]
  · linear_combination (-1:K)^i * entry P i j * (h j) * (-1) - (-1:K)^j * entry P i j * (h i)
  · linear_combination (-1:K)^i * entry Q i j * (h j) - (-1:K)^j * entry Q i j * (h i)

omit [IsAlgClosed K] in
theorem Terminal.through (h : Terminal P Q J) (hn : 0 < n)
    (hs : ∀ i, 0 < i → i < n → ∀ j, 5 ≤ j → (i+j)%2 = 1 → entry P i j = 0) :
    Matches P Q n := by
  induction n,hn using Nat.le_induction with
  | base => exact h.matches
  | succ i hi ih =>
    have hm := ih (fun j hj hj' => hs j hj (by omega))
    have hd : (coeffX (P-mirror P) i).natDegree ≤ 4 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [coeffX_sub,coeff_sub,coeffX_coeff,coeffX_coeff,mirror_entry]
      by_cases hh : (i+j)%2 = 1
      · rw [hs i hi (by omega) j hj hh,mul_zero,sub_self]
      have he : Even (i+j) := Nat.even_iff.mpr (by omega)
      rw [he.neg_one_pow,one_mul,sub_self]
    obtain ⟨hu,hv⟩ := parity P Q i
    obtain ⟨h₁,h₂⟩ := rigid (h.linear hm) h.degree h.jn h.base hd h.even h.odd hu hv
    exact ⟨dvd_succ_of_coeffX hm.1 h₁,dvd_succ_of_coeffX hm.2 h₂⟩

end J2.ThreeEightyFour.Twelve

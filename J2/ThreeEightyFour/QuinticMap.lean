module

public import J2.ThreeEightyFour.QuinticStart
public import J2.FiveOrbit.Weight
import J2.Approx.Weight

/-! # The monomial chart at the fivefold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K}  {i j n b m q : ℕ}

open MvPolynomial
omit [CharZero K] [IsAlgClosed K]
variable {l r s t : ℕ}

/-- The exponents after replacing x by X²Y and y by X³Y,
then removing X^(3m) Y^m. -/
def loc (m : ℕ) (e : Exponent) :=
  idx (2*e 0+3*e 1-3*m) (e 0+e 1-m)

def view (m : ℕ) : Plane K →ₗ[K] Plane K :=
  (Finsupp.lsum K (fun e : Exponent => monomial (loc m e))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem mon (m : ℕ) (e : Exponent) (a : K) :
    view m (monomial e a) = monomial (loc m e) a := by
  unfold view
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,AddMonoidAlgebra.coeffLinearEquiv_apply]
  change (Finsupp.lsum K _) (Finsupp.single e a) = _
  rw [Finsupp.lsum_single]

abbrev Fits (P : Plane K) (m : ℕ) := Bound (inward 3 2) P (-((3:ℤ)*m))

theorem inside (hp : Fits P m) {e : Exponent} (he : e ∈ P.support) :
    3*m ≤ 2*e 0+3*e 1 := by
  have h := hp _ he
  rw [wt_inward] at h
  omega

theorem hit {e : Exponent} (he : e ∈ (view m P).support) :
    ∃ d ∈ P.support, e = loc m d := by
  by_contra! h
  apply mem_support_iff.mp he
  rw [P.as_sum,map_sum,coeff_sum]
  apply Finset.sum_eq_zero
  intro d hd
  rw [mon,coeff_monomial,ite_eq_right (Ne.symm (h d hd))]

theorem read (hp : Fits P m) (hi : i+n = 3*t) (hj : j+2*t = m+n) :
    entry (view m P) n t = entry P i j := by
  rw [entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := inside hp hd
  have h' : loc m d = idx n t ↔ d = idx i j := by
    rw [loc,idx_eq_iff]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right]
      omega
  rw [mon,coeff_monomial,coeff_monomial]
  simp only [h']

theorem mul (hp : Fits P m) (hq : Fits Q l) :
    view (m+l) (P*Q) = view m P * view l Q := by
  rw [P.as_sum,Q.as_sum,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h₁ := inside hp he
  have h₂ := inside hq hd
  have hl : loc (m+l) (e+d) = loc m e+loc l d := by
    apply exp_ext <;> simp only [loc,idx_left,idx_right,Finsupp.add_apply] <;> omega
  rw [monomial_mul_monomial,mon,mon,mon,monomial_mul_monomial,hl]

theorem power (hp : Fits P m) (n : ℕ) :
    view (n*m) (P^n) = view m P ^ n := by
  induction n with
  | zero =>
    rw [zero_mul,pow_zero,pow_zero,← MvPolynomial.C_1]
    change view 0 (monomial 0 (1:K)) = monomial 0 1
    rw [mon]
    simp [loc,monomial_pair]
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ,mul (hp.inward_power n) hp,ih]

theorem weighted (hp : Fits P m) (l n : ℕ) :
    view (l+n*m) (y K^l*P^n) = view m P ^ n := by
  have hy : Fits (y K^l) l := ((bound_y _ _).pow l).mono (by rw [inward_one]; omega)
  have h₁ : view 1 (y K) = 1 := by
    rw [y,MvPolynomial.X,mon,← MvPolynomial.C_1]
    change monomial _ (1:K) = monomial 0 1
    simp [loc,monomial_pair]
  have hv : view l (y K^l) = 1 := by
    have ht : Fits (y K) 1 := bound_y K _
    simpa [h₁] using power ht l
  rw [mul hy (hp.inward_power n),hv,one_mul,power hp]

theorem window (hp : Fits P m) (hl : Level (dir 1 1) P (m+l)) :
    ∀ {n t : ℕ}, entry (view m P) n t ≠ 0 → n ≤ 3*t ∧ 2*t ≤ m+n ∧ t ≤ l := by
  intro n t he
  obtain ⟨d,hd,h⟩ := hit (mem_support_iff.mpr he)
  have h₁ := inside hp hd
  have h₂ := hl d hd
  rw [wt_dir,dir_one] at h₂
  rw [loc,idx_eq_iff] at h
  omega

theorem mask (hp : Fits P m) (he : x K^q ∣ P) (hl : 3*t < q+n) :
    entry (view m P) n t = 0 := by
  by_contra hn
  obtain ⟨d,hd,h⟩ := hit (mem_support_iff.mpr hn)
  have h₁ := inside hp hd
  have h₂ := x_order_le he hd
  rw [loc,idx_eq_iff] at h
  omega

end J2.ThreeEightyFour.Quintic

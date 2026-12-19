module

public import J2.ThreeEightyFour.TwelveOdd
import J2.Lower.Exact
import J2.GD.Orders

/-! # Removing the cube of the initial polynomial in the odd variation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {D S R A B : K[X]}

def Flow (n : ℕ) (f D R : K[X]) : Prop :=
  (6-n:K[X])*D = 2*(6-n:K[X])*f*derivative f*R - 8*f^2*derivative R

omit [IsAlgClosed K] in
/-- The prescribed local vanishing of the small row rules out poles at every root. -/
private theorem local_order (h : (6-n:K[X])*C J*f^2*D =
        (18-n:K[X])*derivative f*S-4*f*derivative S)
    (hs : S ≠ 0) (hf : f ≠ 0) (hn : n%2 = 1) (hl : n ≤ 7)
    (hm : f.rootMultiplicity z = i) (hi : i = 1 ∨ i = 3)
    (hd : (X-C z)^(2*i-1) ∣ D) : 3*i ≤ S.rootMultiplicity z := by
  obtain ⟨A,ha,ha'⟩ := order_factor hf z
  rw [hm] at ha
  obtain ⟨B,hb,hb'⟩ := order_factor hs z
  obtain ⟨W,rfl⟩ := hd
  let L := X-C z
  have he : L^(i+S.rootMultiplicity z)*
      ((18-n:K[X])*(i*A+L*derivative A)*B-4*A*((S.rootMultiplicity z:K[X])*B+L*derivative B)) =
      L^(4*i)*((6-n:K[X])*C J*A^2*W) := by
    have hh := congrArg (fun p : K[X] => (X-C z)*p) h
    rw [mul_sub,← mul_assoc (X-C z) ((18-n)*derivative f) S,mul_left_comm (X-C z) (18-n:K[X]),
      at_order_derivative ha] at hh
    rw [mul_left_comm (X-C z) (4*f),at_order_derivative hb,ha] at hh
    nth_rw 1 [hb] at hh
    rw [show 4*i = 1+2*i+(2*i-1) by omega,pow_add,pow_add,pow_add,pow_one,
      show L^(2*i) = (L^i)^2 by rw [mul_comm, pow_mul]]
    unfold L
    linear_combination -hh
  by_contra! hg
  have hv := eval_eq_zero_of_order_lt he (by omega)
  have ht : (18-n:K)*i-4*(S.rootMultiplicity z:K) ≠ 0 := by
    have h₀ : ((18-n)*i:ℕ) ≠ 4*S.rootMultiplicity z := by rcases hi with rfl|rfl <;> omega
    have h₁ : (((18-n)*i:ℕ):K) ≠ ((4*S.rootMultiplicity z:ℕ):K) := Nat.cast_injective.ne h₀
    rw [Nat.cast_mul,Nat.cast_sub (by omega : n ≤ 18),Nat.cast_mul] at h₁
    exact sub_ne_zero.mpr (by norm_num at h₁;exact h₁)
  simp only [L,eval_sub,eval_X,eval_C,sub_self,eval_mul,eval_add,zero_mul,add_zero,
    eval_natCast,eval_ofNat] at hv
  apply mul_ne_zero (mul_ne_zero ht ha') hb'
  linear_combination hv

/-- At each root the small odd row vanishes to one less than twice the multiplicity. -/
def Flat (f D : K[X]) : Prop :=
  ∀ z : K, (X-C z)^(2*f.rootMultiplicity z-1) ∣ D

theorem reduce (h : Column P Q f J) (l : Lift P Q)
    (hp : OddGap P n) (hq : OddGap Q n) (hn : n%2 = 1) (hl : n ≤ 7)
    (hd : (coeffX P n).natDegree ≤ 24+n) (hm : Flat f (coeffX P n)) :
    2*coeffX Q n = 3*f*coeffX P n ∧
    ∃ R : K[X], R.natDegree ≤ 2+n ∧ Flow n f (coeffX P n) R := by
  obtain ⟨ht,S,hS,he⟩ := variation h l hp hq hn (by omega) hd
  refine ⟨ht,?_⟩
  have hv : f^3 ∣ S := by
    by_cases hs : S = 0
    · rw [hs]; exact dvd_zero _
    apply GD.dvd_of_orders (pow_ne_zero _ h.monic.ne_zero)
    intro z
    rw [order_pow h.monic.ne_zero]
    by_cases hz : f.rootMultiplicity z = 0
    · simp [hz]
    exact local_order he hs h.monic.ne_zero hn hl rfl
      (by by_cases hi : f.rootMultiplicity z = 3
          · exact .inr hi
          have := h.orders z hi
          omega) (hm z)
  obtain ⟨T,rfl⟩ := hv
  have hdT : T.natDegree ≤ 2+n := by
    by_cases hz : T = 0
    · simp [hz]
    rw [natDegree_mul (pow_ne_zero _ h.monic.ne_zero) hz,natDegree_pow,h.degree] at hS
    omega
  have hJ : 2*J ≠ 0 := mul_ne_zero (by norm_num) h.jn
  refine ⟨C (2*J)⁻¹*T,by rwa [natDegree_C_mul (inv_ne_zero hJ)],?_⟩
  have hu : 2*C J * C (2*J)⁻¹ = 1 := by
    rw [← map_ofNat C 2,← map_mul,← map_mul,mul_inv_cancel₀ hJ,map_one]
  unfold Flow
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr h.jn) (pow_ne_zero 2 h.monic.ne_zero))
  rw [derivative_mul,derivative_pow] at he
  rw [derivative_C_mul]
  norm_num [map_ofNat] at he
  linear_combination he + (4*f^4*derivative T-(6-n:K[X])*f^3*derivative f*T)*hu

omit [CharZero K] [IsAlgClosed K] in
private theorem euler (A : K[X]) : (X*derivative A).natDegree ≤ A.natDegree ∧
    ∀ i, (X*derivative A).coeff i = i*A.coeff i := by
  have he (i : ℕ) : (X*derivative A).coeff i = i*A.coeff i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative,mul_comm,Nat.cast_succ]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_,he⟩
  intro i hi
  rw [he,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

omit [IsAlgClosed K] in
theorem Flow.degree (h : Flow n f D R) (hl : f.natDegree = 12) (hd : D.natDegree ≤ 24+i) :
    R.natDegree ≤ i+1 ∨ R.natDegree+3*n = 18 := by
  by_cases hr : R.natDegree ≤ i+1
  · exact .inl hr
  right
  have r : R ≠ 0 := by rintro rfl; simp at hr
  have hf : f ≠ 0 := by rintro rfl; simp at hl
  have hu : (6-n:K[X])*(X*D) = 2*(6-n:K[X])*(f*(X*derivative f)*R)
      -8*(f^2*(X*derivative R)) := by
    unfold Flow at h
    linear_combination X*h
  have hd' : (X*D).natDegree < f.natDegree+f.natDegree+R.natDegree :=
    lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X]; omega)
  have hv := congrArg (fun A : K[X] => A.coeff (f.natDegree+f.natDegree+R.natDegree)) hu
  simp only [sub_mul,mul_sub,mul_assoc (2:K[X]),coeff_sub,coeff_ofNat_mul,coeff_natCast_mul,
    coeff_eq_zero_of_natDegree_lt hd'] at hv
  rw [coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le.trans (Nat.add_le_add le_rfl (euler f).1))
    le_rfl,coeff_mul_add_eq_of_natDegree_le le_rfl (euler f).1,
    pow_two,coeff_mul_add_eq_of_natDegree_le natDegree_mul_le (euler R).1,
    coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,(euler f).2,(euler R).2] at hv
  have hh : (R.natDegree:K)+3*n = 18 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf)) (show R.coeff R.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr r)) (show (8:K) ≠ 0 by norm_num))
    rw [hl] at hv ⊢
    norm_num at hv
    change _ * (f.coeff 12 ^ 2 * R.leadingCoeff * 8) = _ * (f.coeff 12 ^ 2 * R.leadingCoeff * 8)
    linear_combination hv
  exact_mod_cast hh

end J2.ThreeEightyFour.Twelve

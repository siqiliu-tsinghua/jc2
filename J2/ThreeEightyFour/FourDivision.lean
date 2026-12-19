module

public import J2.ThreeEightyFour.FourResponse
import J2.Quintic.Shift

/-! # A residue equation from the quadratic coefficient of a polynomial quotient -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {i j n p : ℕ}
    {A B U₁ V₁ : K[X]} {k m u v w₁ r : K}

variable {S L : Plane K} {t : ℕ} {W Z : K[X]} {r' v' : K}

theorem low_degree (hr : Low R t) (ht : 0 < t) (i : ℕ) :
    (coeffX R i).natDegree < t := by
  suffices (coeffX R i).natDegree ≤ t-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra h
  have hh := hr _ (MvPolynomial.mem_support_iff.mpr h)
  rw [wt_axis,idx_right] at hh
  omega

theorem quotient_gap (h : OddGap P n) (g : OddGap Q n) (hm : MonicY P t)
    (ht : 0 < t) (hr : Low R t) (he : Q = P*L+R) : OddGap L n := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi ho
    have hl : OddGap L i := fun j hj => ih j hj (hj.trans hi)
    have hv := g i hi ho
    rw [he,coeffX_add,(h.before hi.le).project hl ho,h i hi ho,zero_mul,add_zero] at hv
    by_contra hz
    have hh := congrArg natDegree (eq_neg_of_add_eq_zero_left hv)
    rw [natDegree_mul hm.border_ne hz,hm.border_degree,natDegree_neg] at hh
    have := low_degree hr ht i
    omega

/-- The response of a polynomial under the odd variation. The coefficient
of the polynomial itself may also include a contribution from a weight. -/
def Move (k m v r : K) (A U : K[X]) : Prop :=
  X^3*U = pulse k m*derivative A + rate v r*A

theorem Flow.move (h : Flow k m w u v A U₁) : Move k m (v*w) (v*u) A U₁ := by
  unfold Flow rate at h
  unfold Move rate
  rw [h,map_mul,map_mul]
  ring

theorem Move.power (h : Move k m v r A U₁) (p : ℕ) :
    Move k m (p*v) (p*r) (A^p) (p*A^(p-1)*U₁) := by
  cases p with
  | zero => simp [Move,rate]
  | succ p =>
    unfold Move at h ⊢
    rw [derivative_pow]
    simp only [rate,map_mul,map_natCast,Nat.add_sub_cancel,pow_succ A] at h ⊢
    linear_combination (↑(p+1:ℕ):K[X])*A^p*h

theorem Move.weight (h : Move k m v r A U₁) (j : ℕ) :
    Move k m (v-j*k) (r-j*m) (X^j*A) (X^j*U₁) := by
  cases j with
  | zero => simpa
  | succ j =>
    unfold Move at h ⊢
    rw [derivative_mul,derivative_X_pow]
    simp only [pulse,rate,map_sub,map_mul,map_natCast,Nat.add_sub_cancel,pow_succ X] at h ⊢
    linear_combination X^j*X*h

theorem reduced_degree (ht : 2 ≤ t) (hr : Low R t) (hz : entry R n (t-1) = 0) :
    (coeffX R n).natDegree ≤ t-2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases he : j = t-1
  · rw [he,coeffX_coeff,hz]
  exact coeff_eq_zero_of_natDegree_lt (by have := low_degree hr (by omega) n; omega)

theorem quadratic_zero {A B L H R T : K[X]}
    (ha : A.natDegree = t) (ht : 2 ≤ t)
    (hr : R.natDegree < t) (hz : T.natDegree ≤ t-2)
    (he : B = A*L+R) (he' : V₁ = A*H+U₁*L+T)
    (hm : Move k m v r A U₁) (hn : Move k m v' r' B V₁) :
    (v'-v) * L.coeff 0 + (2*m+(r'-r))*L.coeff 2 = 0 := by
  let D := pulse k m*derivative L + rate (v'-v) (r'-r)*L-X^3*H
  have hd : A*D = X^3*T-pulse k m*derivative R-rate v' r'*R := by
    unfold Move at hm hn
    rw [he,he',map_add,derivative_mul] at hn
    unfold D rate
    simp only [rate,map_sub] at hm hn ⊢
    linear_combination L*hm - hn
  have hh : (A*D).natDegree ≤ t+1 := by
    have h₁ : (pulse k m).natDegree ≤ 3 := by unfold pulse; compute_degree!
    have h₂ : (rate v' r').natDegree ≤ 2 := by unfold rate; compute_degree!
    have h₃ : (derivative R).natDegree ≤ R.natDegree-1 := natDegree_derivative_le _
    rw [hd]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · apply natDegree_mul_le.trans
      rw [natDegree_X_pow]
      omega
    · apply natDegree_mul_le.trans
      omega
    apply natDegree_mul_le.trans
    omega
  have hD : D.coeff 2 = 0 := by
    by_cases he : D = 0
    · simp [he]
    have hA : A ≠ 0 := fun h => by simp [h] at ha; omega
    rw [natDegree_mul hA he,ha] at hh
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  unfold D pulse rate at hD
  simp only [coeff_sub,coeff_add,add_mul,mul_assoc,coeff_C_mul,coeff_X_pow_mul',coeff_X_mul,
    coeff_derivative] at hD
  norm_num at hD
  linear_combination hD

/-- The weight is y^j and both coordinates are raised to the power p. -/
def Moment (A B : K[X]) (k m w u : K) (p j : ℕ) : Prop :=
  ∃ L R : K[X], X^j*B^p = A^p*L+R ∧ R.natDegree < p*12 ∧
    (4*p*w-j*k)*L.coeff 0 + (4*p*u+(2-j)*m)*L.coeff 2 = 0

theorem moment [CharZero K] [IsAlgClosed K] (hp : Table P 3) (hq : Table Q 4)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3)
    (h : OddGap P n) (g : OddGap Q n) (hn : n%2 = 1)
    (hS : Response (border P) (border Q) (coeffX P n) (coeffX Q n) n r k m w u)
    (hp' : 0 < p) (hn' : 12*p+11*(j+1) < 3*n+32) :
    Moment (border P) (border Q) k m w u p j := by
  obtain ⟨R,hr,⟨L,he⟩,hz⟩ := tail hp hq hj hp' hn'
  have he' := sub_eq_iff_eq_add.mp he
  have hb := congrArg border he'
  rw [map_mul,map_pow,border_y,map_pow,map_add,map_mul,map_pow] at hb
  have hm : MonicY (P^p) (p*12) := hp.monic.pow p
  have h₁ : OddGap (y K^j*Q^p) n := by
    intro i hi hi'
    rw [← vertical_X,← map_pow,coeffX_vertical_mul,g.pow p _ hi hi',mul_zero]
  have hl := quotient_gap (h.pow p) h₁ hm (by omega) hr he'
  have hd : (border P^p).natDegree = p*12 := by rw [← map_pow]; exact hm.border_degree
  have hR : (border R).natDegree < p*12 := by
    rw [← coeffX_zero]; exact low_degree hr (by omega) 0
  have hv := congrArg (fun S => coeffX S n) he'
  rw [← vertical_X,← map_pow,coeffX_vertical_mul,coeffX_add,(h.pow p).project hl hn,map_pow,
    g.power hn,h.power hn] at hv
  have ht := quadratic_zero hd (by omega) hR (reduced_degree (by omega) hr hz) hb hv
    (hS.first.move.power p) ((hS.second.move.power p).weight j)
  refine ⟨_,_,hb,hR,?_⟩
  linear_combination ht

structure Moments (A B : K[X]) (n : ℕ) (k m w u : K) : Prop where
  one : Moment A B k m w u 1 0
  two : 3 ≤ n → Moment A B k m w u 2 0
  three : 5 ≤ n → Moment A B k m w u 1 2
  four : 9 ≤ n → Moment A B k m w u 2 2

theorem moments [CharZero K] [IsAlgClosed K] (hp : Table P 3) (hq : Table Q 4)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3)
    (h : OddGap P n) (g : OddGap Q n) (hn : n%2 = 1)
    (hS : Response (border P) (border Q) (coeffX P n) (coeffX Q n) n r k m w u) :
    Moments (border P) (border Q) n k m w u :=
  ⟨moment hp hq hj h g hn hS (by decide) (by omega),
    fun _ => moment hp hq hj h g hn hS (by decide) (by omega),
    fun _ => moment hp hq hj h g hn hS (by decide) (by omega),
    fun _ => moment hp hq hj h g hn hS (by decide) (by omega)⟩

end J2.ThreeEightyFour.FourOrbit

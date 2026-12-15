module

public import J2.TwoTwentyEight.EndpointRows

/-! # Homogeneous linear and quadratic conditions for the two endpoints -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Residue
open Check (value)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ} {D E U V : Polynomial K} {N : Polynomial K} {u w c d : K} {σ : ℕ → K} {τ : ℕ → K} {v t r x y p q a b : K}

/-- Two separate residuals for a linear fifth row. Their sum also
vanishes for a quadratic row by the two-point Hermite formula. -/
def leftGap (M : Polynomial K) (x y r d u w : K) :=
  2*(r^4*momentValue (M.eval 1) y (r*d)-momentValue (M.eval 0) x d)-
    momentSlope (M.eval 0) x (-1) d u w

def rightGap (M : Polynomial K) (x y r d v t : K) :=
  2*(r^4*momentValue (M.eval 1) y (r*d)-momentValue (M.eval 0) x d)-
    r^4*momentSlope (M.eval 1) y 1 (r*d) v t

inductive Constraints (M D E : Polynomial K) (L R : K) : Prop
  | full (hl : L+R = 0) (hv : (16*E-7*D^2).natDegree ≤ 4)
  | line (hl : L = 0) (hr : R = 0) (hd : D.coeff 6 = 0 ∨
      D.coeff 5+(2-M.coeff 1)*D.coeff 6 = 0) (hv : (16*E-7*D^2).natDegree ≤ 6)
  | short (hl : L = 0) (hr : R = 0) (hd : D.natDegree ≤ 4) (hv : (16*E-7*D^2).natDegree ≤ 7)
  | pair (hd : D.natDegree ≤ 4) (hl : 16*D.coeff 3+(18-14*M.coeff 1)*D.coeff 4 = 0)
      (hv : (32*E-15*D^2).natDegree ≤ 6)

/-- The fourth coefficient of the cube of the mean in the reciprocal
coordinate. Only the constant through fourth coefficients of the
inverse cube of the denominator are needed. -/
def inverseCube (W : Polynomial K) :=
  let X := 1-W
  1+3*X+6*X^2+10*X^3+15*X^4

def meanTerm (M D : Polynomial K) :=
  ((reflect 7 D)^3 * inverseCube (reflect 6 (span K^2*M))).coeff 4

/-- In the moving case the two rows may grow by one and two degrees.
The mean then supplies an extra cubic relation. -/
abbrev Conditions (moving : Bool) (M D E : Polynomial K) (L R : K) : Prop :=
  if moving then L+R = 0 ∧ (16*E-7*D^2).natDegree ≤ 4 ∧ meanTerm M D = 0
  else Constraints M D E L R

abbrev firstLimit (moving : Bool) : ℕ := if moving then 7 else 6
abbrev secondLimit (moving : Bool) : ℕ := if moving then 14 else 12

def Criteria (moving : Bool) (P Q : Plane K) (f : Polynomial K) : Prop :=
  ∀ {M D E N : Polynomial K} {Z : Plane K}, Mother f M → Rows P M D E →
    Cleared P Q Z → coeffX Z 5 = span K^4*N →
      D.natDegree ≤ firstLimit moving ∧ E.natDegree ≤ secondLimit moving ∧
        (if moving then N.natDegree ≤ 2 ∧ (16*E-7*D^2).natDegree ≤ 4 ∧ meanTerm M D = 0
        else Regime M D E N)

omit [CharZero K] [IsAlgClosed K] in
theorem criteria_of_regime {P Q : Plane K} {f : Polynomial K} (hp : Bound (axis 1) P 32)
    (hg : HasRegime P Q f) : Criteria false P Q f := by
  intro M D E N Z hm r t hn
  have hd := r.first_bound hm (k := 6) (hp.horizontal_degree _)
  exact ⟨hd,r.second_bound (k := 12) (hp.horizontal_degree _),hg hm r t hn hd⟩

structure Input (M : Polynomial K) (x p q y a b r d u v w t : K)
    (U V D E : Polynomial K) (moving : Bool := false) : Prop where
  ud : U.natDegree ≤ 10
  vd : V.natDegree ≤ 12
  dd : D.natDegree ≤ firstLimit moving
  ed : E.natDegree ≤ secondLimit moving
  first : firstOp M U = D
  second : secondOp M V = 9*D^2-16*E
  remainder : M ∣ span K*derivative M*V+D^2
  left : Point M D E 0 (-1) d p q u w
  right : Point M D E 1 1 (r*d) a b v t
  cases : Conditions moving M D E (leftGap M x y r d u w) (rightGap M x y r d v t)

section
omit [CharZero K] [IsAlgClosed K]

theorem hermite (h : N.natDegree ≤ 2) :
    (derivative N).eval 0+(derivative N).eval 1 = 2*(N.eval 1-N.eval 0) := by
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, N = C x+C y*X+C z*X^2 := by
    refine ⟨N.coeff 0,N.coeff 1,N.coeff 2,?_⟩
    simpa [Finset.sum_range_succ] using N.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  norm_num [derivative_mul,derivative_pow]; ring

theorem constant_slope (h : N.natDegree ≤ 1) (z : K) :
    (derivative N).eval z = N.eval 1-N.eval 0 := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, N = C x+C y*X := by
    refine ⟨N.coeff 0,N.coeff 1,?_⟩
    simpa [Finset.sum_range_succ] using N.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
  simp [derivative_mul]

theorem Regime.constraints (h : Regime M D E N)
    (h₀ : MomentJet N 0 (-1) (M.eval 0) x d u w)
    (h₁ : MomentJet N 1 1 (M.eval 1) y (r*d) v t) (hd : d ≠ 0) :
    Constraints M D E (leftGap M x y r d u w) (rightGap M x y r d v t) := by
  have hL : d^4*leftGap M x y r d u w = 2*(N.eval 1-N.eval 0)-2*(derivative N).eval 0 := by
    rw [leftGap,h₀.base,h₁.base,h₀.next]; ring
  have hR : d^4*rightGap M x y r d v t = 2*(N.eval 1-N.eval 0)-2*(derivative N).eval 1 := by
    rw [rightGap,h₀.base,h₁.base,h₁.next]; ring
  have hh (hn : N.natDegree ≤ 1) :
      leftGap M x y r d u w = 0 ∧ rightGap M x y r d v t = 0 := by
    rw [constant_slope hn,sub_self] at hL hR
    exact ⟨(mul_eq_zero.mp hL).resolve_left (pow_ne_zero _ hd),
      (mul_eq_zero.mp hR).resolve_left (pow_ne_zero _ hd)⟩
  cases h with
  | full hn hv =>
    refine .full (mul_left_cancel₀ (pow_ne_zero 4 hd) ?_) hv
    rw [mul_add,hL,hR,mul_zero]
    linear_combination -2*hermite hn
  | line hn hd hv => exact .line (hh hn).1 (hh hn).2 hd hv
  | short hn hd hv => exact .short (hh hn).1 (hh hn).2 hd hv
  | pair hd hl hv => exact .pair hd hl hv

end

def calibratedInput (moving : Bool) (M : Polynomial K) (σ τ : ℕ → K) (r d u v w t : K)
    (U V D E : Polynomial K) :=
  Input M (value σ 257) (value σ 71) (value σ 73)
    (value τ 257) (value τ 71) (value τ 73) r d u v w t U V D E moving

theorem Sevens.finite_input {moving : Bool} (g : Sevens P Q f J)
    (hg : Criteria moving P Q f) (hm : Mother f M) :
    ∃ (σ τ : ℕ → K) (r d u v w t : K) (U V D E : Polynomial K),
      OneSixtyEight.Seven.Frame σ ∧ value σ 257 = value σ 263 ∧
      OneSixtyEight.Seven.Frame τ ∧ value τ 257 = value τ 263 ∧
      value σ 101*value σ 197*(-M.eval 0)^5 =
        value τ 101*value τ 197*(M.eval 1)^5*r^17 ∧
      d ≠ 0 ∧ calibratedInput moving M σ τ r d u v w t U V D E := by
  obtain ⟨Z,hz⟩ := g.clear
  obtain ⟨N,hn⟩ := hz.dvd g (i := 5) (l := 4) (by decide)
  obtain ⟨D,E,rows⟩ := g.rows hm
  obtain ⟨U,hu⟩ := rows.first_primitive hm g
  obtain ⟨V,hv⟩ := rows.second_primitive hm g
  obtain ⟨hd,he,hc⟩ := hg hm rows hz hn
  obtain ⟨hu',hv'⟩ := primitive_degrees hm
    (hd.trans (by cases moving <;> decide)) (he.trans (by cases moving <;> decide)) hu hv
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  have s := hz.site g hm e₀
  have t := hz.site g hm e₁
  obtain ⟨d,σ,a⟩ := s.normalize
  obtain ⟨d',τ,b⟩ := t.normalize
  obtain ⟨u,w,k,h₀⟩ := s.moves
  obtain ⟨v,l,j,h₁⟩ := t.moves
  let r := d'/d
  have hr : r*d = d' := div_mul_cancel₀ _ a.dn
  have hb := b.constant
  have ha := a.constant
  rw [neg_one_mul] at ha
  rw [one_mul,← hr,mul_pow] at hb
  refine ⟨σ,τ,r,d,u,v,w,l,U,V,D,E,a.frame,a.same,b.frame,b.same,?_,a.dn,
    hu',hv',hd,he,hu,hv,rows.remainder hv,rows.point e₀ hm g.first s a h₀,?_,?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 17 a.dn)
    linear_combination ha-hb
  · rw [hr]; exact rows.point e₁ hm g.first t b h₁
  have hL := hz.moment_jet e₀ s a h₀ hn
  have hR := hz.moment_jet e₁ t b h₁ hn
  rw [← hr] at hR
  cases moving
  · exact Regime.constraints hc hL hR a.dn
  simp only [ite_true] at hc
  refine ⟨mul_left_cancel₀ (pow_ne_zero 4 a.dn) ?_,hc.2⟩
  rw [mul_add,mul_zero,leftGap,rightGap]
  have eq := hermite hc.1
  rw [hL.base,hR.base] at eq
  linear_combination hL.next+hR.next-2*eq

end J2.TwoTwentyEight

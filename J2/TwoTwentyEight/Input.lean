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

structure Input (M : Polynomial K) (x p q y a b r d u v w t : K)
    (U V D E : Polynomial K) : Prop where
  ud : U.natDegree ≤ 10
  vd : V.natDegree ≤ 12
  dd : D.natDegree ≤ 6
  ed : E.natDegree ≤ 12
  first : firstOp M U = D
  second : secondOp M V = 9*D^2-16*E
  remainder : M ∣ span K*derivative M*V+D^2
  left : Point M D E 0 (-1) d p q u w
  right : Point M D E 1 1 (r*d) a b v t
  cases : Constraints M D E (leftGap M x y r d u w) (rightGap M x y r d v t)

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

theorem Regime.constraints (h : Regime M D E N) (hD : D.natDegree ≤ 5)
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
  | line hn hv => exact .line (hh hn).1 (hh hn).2 (.inl (coeff_eq_zero_of_natDegree_lt (by omega))) hv
  | short hn hd hv => exact .short (hh hn).1 (hh hn).2 hd hv
  | pair hd hl hv => exact .pair hd hl hv

end

def calibratedInput (M : Polynomial K) (σ τ : ℕ → K) (r d u v w t : K)
    (U V D E : Polynomial K) :=
  Input M (value σ 257) (value σ 71) (value σ 73)
    (value τ 257) (value τ 71) (value τ 73) r d u v w t U V D E

theorem Twin.finite_input (h : Twin P Q R f J) (hm : Mother f M) :
    ∃ (σ τ : ℕ → K) (r d u v w t : K) (U V D E : Polynomial K),
      OneSixtyEight.Seven.Frame σ ∧ value σ 257 = value σ 263 ∧
      OneSixtyEight.Seven.Frame τ ∧ value τ 257 = value τ 263 ∧
      value σ 101*value σ 197*(-M.eval 0)^5 =
        value τ 101*value τ 197*(M.eval 1)^5*r^17 ∧
      d ≠ 0 ∧ calibratedInput M σ τ r d u v w t U V D E := by
  obtain ⟨A,B,C,g,hg⟩ := h.cases
  obtain ⟨Z,hz⟩ := g.core.clear
  obtain ⟨N,hn⟩ := hz.dvd g.core (i := 5) (l := 4) (by decide)
  obtain ⟨D,E,rows⟩ := g.core.rows hm
  obtain ⟨U,hu⟩ := rows.first_primitive hm g.core
  obtain ⟨V,hv⟩ := rows.second_primitive hm g.core
  obtain ⟨hd,he,hu',hv'⟩ := rows.bounds hm g.table.monic hu hv
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  have s := hz.site g.core hm e₀
  have t := hz.site g.core hm e₁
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
    hu',hv',hd.trans (by decide),he.trans (by decide),hu,hv,rows.remainder hv,rows.point e₀ hm g.first s a h₀,?_,?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 17 a.dn)
    linear_combination ha-hb
  · rw [hr]; exact rows.point e₁ hm g.first t b h₁
  apply (rows.regime hm g hg hz hn).constraints hd (hz.moment_jet e₀ s a h₀ hn) _ a.dn
  rw [hr]
  exact hz.moment_jet e₁ t b h₁ hn

end J2.TwoTwentyEight

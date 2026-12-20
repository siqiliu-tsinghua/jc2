module

public import J2.ThreeEightyNine.TwoCompare
public import J2.ThreeEightyNine.TwoErase

/-! # The homogeneous cubic, quadratic and quintic tests -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K} {F L W : K[X]} {t p : K}

/-- The coefficients of F relative to X−b. -/
structure Forms (A b : K) (F : K[X]) where
  B : K
  U : K
  D : K
  eqn : F = (X-C b)*((X-C b)^2+C B*(X-C b)+C U)+C D

omit [CharZero K] [IsAlgClosed K] in
theorem Mother.forms (h : Mother f F L W c) (A b : K) : Nonempty (Forms A b F) := by
  let r := F.coeff 2
  let s := F.coeff 1
  let t := F.coeff 0
  have he : F = C t+C s*X+C r*X^2+X^3 := by
    simpa [Finset.sum_range_succ,h.three,h.cubic.coeff_natDegree,r,s,t,
      show F.coeff 3 = 1 from h.three ▸ h.cubic.coeff_natDegree] using
      F.as_sum_range_C_mul_X_pow' (show F.natDegree < 4 by rw [h.three]; decide)
  refine ⟨r+3*b,s+2*r*b+3*b^2,t+s*b+r*b^2+b^3,?_⟩
  rw [he]
  simp only [map_add,map_mul,map_pow,map_ofNat]
  ring

namespace Forms

variable (m : Forms A b F)

/-- The quadratic R and its degree-two test H. -/
def quad (p : K) := (X-C b)^2+C m.B*(X-C b)+C (m.U-p)
def H₂ (p : K) := line2 b^2+MvPolynomial.C m.B*x K*line2 b+
  MvPolynomial.C (m.U-p)*x K^2-MvPolynomial.C A

def q := line2 b*m.H₂ 0+MvPolynomial.C m.D*x K^3

def Q₅ (p t : K) := m.H₂ p*m.q-MvPolynomial.C t*x K^3

def square (t : K) := m.q^2-MvPolynomial.C t*x K^3*line2 b

omit [CharZero K] [IsAlgClosed K]

theorem expansion (p : K) : F = (X-C b)*m.quad p+C p*(X-C b)+C m.D := by
  unfold quad
  rw [map_sub]
  exact m.eqn.trans (by ring)

theorem degree (p : K) : (m.quad p).natDegree = 2 := by
  have h₂ : ((X-C b)^2).natDegree = 2 := by rw [natDegree_pow,natDegree_X_sub_C]
  have h₁ : (C m.B*(X-C b)).natDegree < 2 :=
    lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_C,natDegree_X_sub_C]; decide)
  unfold quad
  rw [natDegree_add_eq_left_of_natDegree_lt,
    natDegree_add_eq_left_of_natDegree_lt (h₁.trans_eq h₂.symm),h₂]
  rw [natDegree_C,natDegree_add_eq_left_of_natDegree_lt (h₁.trans_eq h₂.symm),h₂]
  decide

theorem test_H (p : K) : Jet K 2 (m.H₂ p) (m.quad p) (-C A) 0 := by
  have h := (((Jet.line b).sq.add ((Jet.single m.B 1).mul (Jet.line b))).add
    (Jet.single (m.U-p) 2)).sub (Jet.constant A).step
  simpa [H₂,quad] using h

theorem test_q : Jet K 3 m.q F (-C A*(X-C b)) 0 := by
  have h := ((Jet.line b).mul (m.test_H 0)).add (Jet.single m.D 3)
  have he : (X-C b)*m.quad 0+C m.D = F := by simpa using (m.expansion 0).symm
  simpa [q,he,mul_comm (X-C b) (-C A)] using h

theorem test_Q (p t : K) : Jet K 5 (m.Q₅ p t) (m.quad p*F)
    (m.quad p*(-C A*(X-C b))+-C A*F-C t) ((-C A)*(-C A*(X-C b))) := by
  simpa [Q₅] using ((m.test_H p).mul m.test_q).sub (Jet.single t 3).step

theorem test_square (t : K) : Jet K 6 (m.square t) (F^2)
    (2*F*(-C A*(X-C b))-C t*(X-C b)) ((-C A*(X-C b))^2) := by
  simpa [square] using m.test_q.sq.sub ((Jet.single t 3).mul (Jet.line b)).step

theorem identity (t : K) :
    m.square t = line2 b*m.Q₅ 0 t+MvPolynomial.C m.D*x K^3*m.q := by
  unfold square Q₅ q
  ring

theorem mid_q : Van 3 (mid b m.q) := by
  rw [q,map_add,map_mul,mid_line,map_mul,map_pow,mid,subst_x]
  exact (((Van.pure 3).right _).right _).add ((Van.pure 3).left _)

theorem mid_Q (p t : K) : Van 3 (mid b (m.Q₅ p t)) := by
  rw [Q₅,map_sub,map_mul,map_mul,map_pow,show mid b (x K) = x K from subst_x _ _]
  exact (m.mid_q.left _).sub ((Van.pure 3).left _)

theorem mid_square (t : K) : Van 6 (mid b (m.square t)) := by
  rw [square,map_sub,map_pow,map_mul,mid_line,map_mul,map_pow,show mid b (x K) = x K from subst_x _ _]
  exact (m.mid_q.pow 2).sub (((Van.pure 3).left _).mul ((Van.pure 3).right _))

end Forms

end J2.ThreeEightyNine.Eights

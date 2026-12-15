module

public import J2.FivePairs.Centre

/-! # Simple orbit equations and the common scale at the fourfold centre -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {k D c m n i j l N : ℕ}

open Approx

open SevenPairs Opposite

open GD

abbrev jac (P Q : Plane K) (J : K) :=
  localJac (↑(3*2:ℕ)) (↑(4*2:ℕ)) (lower P) (upper Q) = MvPolynomial.C J*x K^((3+4)*2-5)

def scale (a J : K) := -(9*J/8)*a^4

variable {E : K[X]}

theorem Lift.outer (d : Lift P a b g T W) (s : Stage P Q a g) (ho : Split g L)
    (he : border W = X^14*g*expand K 2 E) (hj : jac P Q J) (hu : L.IsRoot u) :
    (E.eval u)^3*u*(derivative L).eval u = scale a J := by
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  have hn : z ≠ 0 := by rintro rfl; exact ho.nz (by simpa [IsRoot] using hu)
  have hz' : g.eval z = 0 := by rw [ho.split,eval_mul,eval_pow,eval_X,expand_eval,hu,mul_zero]
  have hz := ho.outer hn ((rootMultiplicity_pos s.monic.ne_zero).mpr hz')
  have hm : (derivative g).eval z ≠ 0 := (TwoHundred.simple_top (P := lower P) (r := 3)
    (α := (a^2)^3) (by rw [s.first,stem,mul_pow,← map_pow]) hz).2
  have hw : (border (weight b^3)).eval z = (z^5)^3 := by
    rw [map_pow,weight,border_balanced,eval_pow,eval_pow,eval_X]
  have hv := weighted_simple (s.child z 1 hz (by decide)) s.first s.second hj
    ((s.ord z).trans hz) (hw.trans_ne (pow_ne_zero _ (pow_ne_zero _ hn))) d.eqn
  have h₁ : (derivative (border W)).eval z = z^14*(derivative g).eval z*E.eval (z^2) := by
    rw [he,derivative_mul,derivative_mul]
    simp only [eval_add,eval_mul,eval_pow,eval_X,expand_eval,hz',mul_zero,zero_mul,add_zero,zero_add]
  have h₂ : (derivative (stem a g)).eval z = a^2*(derivative g).eval z := by
    rw [stem,derivative_C_mul,eval_mul,eval_C]
  have h₃ : (derivative g).eval z = 2*z^5*(derivative L).eval (z^2) := by
    rw [ho.split,derivative_mul,derivative_expand]
    simp [expand_eval,show L.eval (z^2) = 0 from hu]
    ring
  rw [h₁,h₂,hw] at hv
  unfold scale
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 45 hn) (pow_ne_zero 2 hm))
  linear_combination hv/2 - z^42*((derivative g).eval z)^2*(E.eval (z^2))^3/2*h₃

theorem terminal_source (s : Stage P Q a g) (ho : Split g L) (hj : jac P Q J) :
    let A := unitLeading (initialCol (lower P) 1 3 12)
    let B := unitLeading (initialCol (upper Q) 1 3 16)
    J = 2*(A.coeff 0*B.coeff 1)*(a^2*L.eval 0)^7 := by
  have c := ho.zero s
  have t := TwoHundred.central_tie c
  let A := initialCol (lower P) 1 3 12
  let B := initialCol (upper Q) 1 3 16
  have h₁ : A.leadingCoeff = (a^2*L.eval 0)^3 := by
    have hd : A.natDegree = 12 := c.first.column_degree t.ap t.bp t.first
    rw [← coeff_natDegree,hd]
    exact (t.first.initial_top t.bp).trans (leading ho s.first)
  have h₂ : B.leadingCoeff = (a^2*L.eval 0)^4 := by
    have hd : B.natDegree = 16 := c.second.column_degree t.ap t.bp t.second
    rw [← coeff_natDegree,hd]
    exact (t.second.initial_top t.bp).trans (leading ho s.second)
  have h₃ : B.coeff 0 = 0 := t.second.initial_gap t.coprime (by decide) (by decide)
  have hb : 3*A*derivative B-4*derivative A*B = C ((3:K)*J/2) := by
    simpa using t.end_eqn (D := 2) (d := 2) hj (by decide) (by decide) (by decide)
  have hv := congrArg (fun f : K[X] => f.coeff 0) hb
  simp [coeff_derivative,h₃] at hv
  change J = 2*((unitLeading A).coeff 0*(unitLeading B).coeff 1)*(a^2*L.eval 0)^7
  rw [unitLeading,unitLeading,coeff_mul_C,coeff_mul_C,h₁,h₂]
  have hn := s.sep
  have hh := ho.nz
  field_simp
  linear_combination -2*hv/3

structure Relation (L E : K[X]) (v r : K) : Prop where
  low : E.natDegree ≤ 4
  nz : v ≠ 0
  points : ∀ u : K, L.IsRoot u → (E.eval u)^3*u*(derivative L).eval u = v
  centre : (E.eval 0)^3*L.eval 0 + v*r = 0
  angle : Quartic r

theorem related (s : Stage P Q a g) (h : Input P Q R f J a b) (ho : Split g L) :
    ∃ E v r, Relation L E v r := by
  obtain ⟨T,W,d⟩ := exists_lift s h ho
  obtain ⟨E,hd,he⟩ := d.divide s ho
  obtain ⟨j,hj,hs⟩ := s.equation
  let A := unitLeading (initialCol (lower P) 1 3 12)
  let B := unitLeading (initialCol (upper Q) 1 3 16)
  let D := A.coeff 0*B.coeff 1
  have hc : TwoHundred.Angle A B :=
    TwoHundred.angle (ho.zero s) (TwoHundred.central_tie (ho.zero s))
  have hn : D ≠ 0 := hc.scalars.last
  have ht : j = 2*D*(a^2*L.eval 0)^7 := terminal_source s ho hs
  have hh : L.eval 0*E.eval 0 = (a^2*L.eval 0)^3*discrepancy A := by
    have hw := d.centre s ho
    rw [he,ho.split,← mul_assoc,← pow_add,mul_assoc,show 14+4 = (0+18:ℕ) by decide] at hw
    have h₀ := coeff_X_pow_mul (expand K 2 L*expand K 2 E) 18 0
    rw [zero_add] at h₀ hw
    rw [h₀,coeff_zero_eq_eval_zero,eval_mul,expand_eval,expand_eval] at hw
    simpa using hw
  refine ⟨E,scale a j,4*discrepancy A^3/(9*D),hd,
    by simp [scale,hj,s.sep],fun _ => d.outer s ho he hs,?_,quartic hc.scalars⟩
  unfold scale
  rw [ht]
  have h₀ := ho.nz
  apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
  rw [mul_zero]
  field_simp
  have hu := congrArg (fun x : K => x^3) hh
  linear_combination 8*hu

end J2.FivePairs

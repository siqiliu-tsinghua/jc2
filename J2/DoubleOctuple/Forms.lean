module

public import J2.DoubleOctuple.Divide

/-! # The two scalar remainders after translation -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue FourClusters

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B D u p : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

structure Forms (P Q U V : Plane K) (p : K[X]) (J a b c : K) : Prop where
  unit : p.eval 0 ≠ 0
  height : p.natDegree ≤ 4
  low : Level (dir 1 2) U 42
  first : P = quad p*U + MvPolynomial.C a*x K^88
  second : Q = quad p*V + (MvPolynomial.C b*x K^131 + MvPolynomial.C c*x K^132)
  equation : localJac 88 132 P Q = MvPolynomial.C J*x K^214
  jn : J ≠ 0

omit [CharZero K] [IsAlgClosed K] in
theorem one_term (hA : A.natDegree ≤ 88) (h : X^88 ∣ A) :
    A = C (A.coeff 88)*X^88 := by
  ext i
  rw [coeff_C_mul_X_pow]
  split_ifs with hi
  · subst i; rfl
  rcases lt_or_gt_of_ne hi with hi|hi
  · exact X_pow_dvd_iff.mp h i hi
  exact coeff_eq_zero_of_natDegree_lt (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem two_terms (hA : A.natDegree ≤ 132) (h : X^131 ∣ A) :
    A = C (A.coeff 131)*X^131 + C (A.coeff 132)*X^132 := by
  ext i
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split_ifs with h₁ h₂
  · omega
  · subst i; simp
  · subst i; simp
  rw [add_zero]
  rcases lt_or_gt_of_ne h₁ with hi|hi
  · exact X_pow_dvd_iff.mp h i hi
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem Scene.forms (h : Scene P Q f J z) :
    ∃ (R S U V : Plane K) (p : K[X]) (a b c : K), Forms R S U V p J a b c := by
  obtain ⟨A,ha⟩ := h.site h.inner
  obtain ⟨B,hb⟩ := h.site h.outer
  obtain ⟨D,p,u,g⟩ := h.fit ha hb
  have hp : Level (dir 1 2) (slide D P) 44 :=
    slide_bound (n := 88) g.middle h.low
  have hq : Level (dir 1 2) (slide D Q) 66 :=
    slide_bound (n := 132) g.middle h.high
  obtain ⟨U,C₀,hU,hu,h₁,h₂⟩ := remainder (n := 88) g.apart
    ((pow_dvd_pow _ (by decide : 88 ≤ 131)).trans g.lift) g.height hp (by decide)
    (by decide) (curve_high ha.first g.first (by decide)) (curve_high hb.first g.second (by decide))
  obtain ⟨V,C₁,hV,_,h₃,h₄⟩ := remainder g.apart g.lift g.height hq (by decide)
    (by decide) (curve_high ha.second g.first (by decide)) (curve_high hb.second g.second (by decide))
  rw [one_term h₁ h₂,map_mul,map_pow,along_C,along_X] at hU
  rw [two_terms h₃ h₄,map_add,map_mul,map_mul,map_pow,map_pow,along_C,along_C,along_X] at hV
  exact ⟨_,_,U,V,p,_,_,_,g.unit,g.height,hu,hU,hV,slide_jac h.equation D,h.jn⟩

end J2.DoubleOctuple

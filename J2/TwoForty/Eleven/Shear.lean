module

public import J2.TwoForty.Eleven.Frame

/-! # Removing the free first variation of the second component -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven
open Polynomial Moment Residue

variable {K : Type*} [Field K] {P Q A B : Plane K} {f : Polynomial K}
    {m M n N i j h k u v : ℕ} {J : K}


def adjusted (P Q : Plane K) (c : K) := Q-MvPolynomial.C c*(x K^3*P)

variable {c : K}

theorem adjusted_angle (p : Window P 9 36 33) (c : K) :
    G (adjusted P Q c) = G Q-MvPolynomial.C c*(x K*F P) := by
  have hs : Window (x K^3) 3 12 11 :=
    ⟨⟨((bound_x K _).pow _).mono (by decide),((bound_x K _).pow _).mono (by decide)⟩,
      ((bound_x K _).pow _).mono (by decide)⟩
  have ht : angle 3 12 11 (x K^3) = x K := by
    rw [angle,Moment.tilt,LinearMap.comp_apply,LinearMap.comp_apply,
      show x K^3 = MvPolynomial.monomial (idx 3 0) 1 by rw [monomial_pair]; simp,
      reindex_monomial,reindex_monomial,reindex_term]
    norm_num [wt_dir,wt_axis]
  have hh : G (x K^3*P) = x K*F P := by
    exact (hs.product p).2.trans (congrArg (· * F P) ht)
  unfold G at hh ⊢
  rw [adjusted,map_sub,MvPolynomial.C_mul',map_smul,hh,MvPolynomial.C_mul']

theorem adjusted_rows (p : Window P 9 36 33) (c : K) :
    border (G (adjusted P Q c)) = border (G Q) ∧
    coeffX (G (adjusted P Q c)) 1 = coeffX (G Q) 1-C c*border (F P) := by
  rw [adjusted_angle p]
  refine ⟨by simp,?_⟩
  rw [coeffX_sub,← mul_assoc,mul_comm (MvPolynomial.C c),mul_assoc,
    ← pow_one (x K),coeffX_pad (m := 1) (n := 0),coeffX_zero,map_mul,border_C]

theorem adjusted_column (h : InnerEleven P Q f J) (hp : Bound (axis 0) P 9)
    (hq : Bound (axis 0) Q 12) (c : K) :
    InnerEleven P (adjusted P Q c) f J ∧ Bound (axis 0) (adjusted P Q c) 12 := by
  refine ⟨⟨⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,h.first,?_,
    h.jn,?_⟩,h.root,h.simple,h.hp,?_⟩,?_⟩
  · simp [adjusted,h.second]
  · change localJac 9 12 P (Q-MvPolynomial.C c*(x K^3*P)) = MvPolynomial.C J*x K^19
    have hL := localJac_pad (by decide : (9:ℤ) ≤ 12) 9 P P
    change localJac 9 12 P (x K^3*P) = x K^3*localJac 9 9 P P at hL
    rw [localJac_sub,localJac_C_mul,hL,show localJac 9 9 P P = 0 by unfold localJac; ring,
      mul_zero,mul_zero,sub_zero]
    exact h.equation
  · exact h.hq.sub (((((bound_x K _).pow _).mul h.hp).C_mul c).mono (by decide))
  · exact hq.sub (((((bound_x K _).pow _).mul hp).C_mul c).mono (by decide))

end J2.TwoForty.AtEleven

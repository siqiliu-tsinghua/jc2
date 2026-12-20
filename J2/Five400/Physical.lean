module

public import J2.Five400.Divide
public import J2.IntegralAxis.Chart

/-! # Reflect the divided pair to the polynomial chart -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


open FourClusters (atCurve atCurve_border)
open MvPolynomial (pderiv)
open GD (Agree)

variable {M : Plane K → K[X]}


variable {o : Fin 5 → Point K} {b₀ : Point K}
    {ζ μ η : Fin 5 → K[X]} {ξ : Fin 5 → K}

section
omit [CharZero K] [IsAlgClosed K]

abbrev phys (e : ℕ) (P : Plane K) := IntegralAxis.chart 4 e P

theorem phys_add (e : ℕ) (P Q : Plane K) :
    phys e (P+Q) = phys e P+phys e Q := by simp [phys,IntegralAxis.chart]

theorem phys_mul (hp : Band P m) (hq : Band Q n) :
    phys (m+n) (P*Q) = phys m P*phys n Q := by
  apply inflateX_injective (by decide : 0 < 4)
  have h := hp.mul hq
  rw [← Nat.cast_add] at h
  rw [map_mul,phys,phys,phys,IntegralAxis.stretch h.grid (by decide),
    IntegralAxis.stretch hp.grid (by decide),IntegralAxis.stretch hq.grid (by decide),
    Nat.cast_add,hp.bound.reindex_mul hq.bound]

theorem phys_term (n i j : ℕ) (c : K) :
    phys n (MvPolynomial.C c*(x K^i*y K^j)) =
      MvPolynomial.C c*(x K^((n-(i+j))/4)*y K^j) := by
  have he := monomial_pair (idx i j) c
  rw [idx_left,idx_right] at he
  rw [phys,IntegralAxis.chart,← he,reindex_monomial,deflateX_monomial,monomial_pair]
  simp only [idx_left,idx_right,wt_dir,mul_one,← Nat.cast_add,Int.toNat_sub]

theorem phys_pad (m : ℕ) (h : Band P n) : phys (m+n) (x K^m*P) = phys n P := by
  have hm : Band (x K^m) m := by simpa using (Band.left K).pow m
  have hp : phys m (x K^m) = 1 := by simpa using phys_term m m 0 (1:K)
  rw [phys_mul hm h,hp,one_mul]


theorem phys_scale (n : ℕ) (c : K) (P : Plane K) :
    phys n (MvPolynomial.C c*P) = MvPolynomial.C c*phys n P := by
  rw [phys,phys,IntegralAxis.chart,IntegralAxis.chart,MvPolynomial.C_mul',map_smul,map_smul,
    MvPolynomial.C_mul']

/-- The constants in the two outputs play no role in the determinant. -/
theorem Relations.physical (h : Relations P Q G H T c d e) (hg : Band G 5)
    (hj : jac (phys 60 P) (phys 80 Q) = MvPolynomial.C J*x K^2) :
    jac (phys 5 G*phys 55 H) (phys 5 G*phys 75 T+MvPolynomial.C e*phys 55 H) =
      MvPolynomial.C J*x K^2 := by
  have h₁ : phys 60 (G*H) = _ := phys_mul (m := 5) (n := 55) hg h.small
  have h₂ : phys 80 (G*T) = _ := phys_mul (m := 5) (n := 75) hg h.large
  have h₃ : phys 60 (x K^60*MvPolynomial.C c) = MvPolynomial.C c := by
    simpa [mul_comm] using phys_term 60 60 0 c
  have h₄ : phys 80 (x K^80*MvPolynomial.C d) = MvPolynomial.C d := by
    simpa [mul_comm] using phys_term 80 80 0 d
  have h₅ : phys 80 (x K^25*H) = phys 55 H := phys_pad (n := 55) 25 h.small
  rw [h.first,h.second,phys_add,phys_add,phys_add,h₁,h₂,h₃,h₄,phys_scale,h₅,
    jac_add_left,jac_C_left,add_zero,jac_add_right,jac_add_right,jac_C_right,add_zero,
    ← jac_add_right] at hj
  exact hj

private def term (a : K) (i j : ℕ) : Plane K := MvPolynomial.C a*(x K^i*y K^j)

theorem Band.quintic (hg : Band G 5) (hm : MonicY G 5) :
    ∃ F : K[X], F.natDegree = 5 ∧
      phys 5 G = vertical F+MvPolynomial.C (entry G 0 1)*x K*y K+
        MvPolynomial.C (entry G 1 0)*x K := by
  have h₅ : entry G 0 5 = 1 := by
    rw [entry,← border_coeff,← hm.border_degree]
    exact hm.border_monic.coeff_natDegree
  have he : G = term (1:K) 0 5+term (entry G 1 4) 1 4+term (entry G 2 3) 2 3+
      term (entry G 3 2) 3 2+term (entry G 4 1) 4 1+term (entry G 5 0) 5 0+
      term (entry G 0 1) 0 1+term (entry G 1 0) 1 0 := by
    apply slice_ext
    intro j
    ext i
    simp only [slice_coeff,term,entry_add,entry_monomial]
    split_ifs
    all_goals try omega
    all_goals first
      | (rcases ‹_ ∧ _› with ⟨rfl,rfl⟩; simp [h₅])
      | (simp; by_contra hn; have := hg.bound_grid hn; omega)
  let F := (X:K[X])^5+C (entry G 1 4)*X^4+C (entry G 2 3)*X^3+C (entry G 3 2)*X^2+
    C (entry G 4 1)*X+C (entry G 5 0)
  refine ⟨F,?_,?_⟩
  · have hc : F.coeff 5 ≠ 0 := by
      norm_num [F,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
    apply le_antisymm _ (le_natDegree_of_ne_zero hc)
    unfold F
    compute_degree
  · conv_lhs => rw [he]
    simp only [term,phys_add,phys_term]
    norm_num [F]
    ring

end

theorem Fitted.linear_ne (h : Fitted P Q R G f l J M o) : entry G 0 1 ≠ 0 := by
  have he := h.orbits.order_zero
  rw [h.mother,order_pow h.quintic.monic.border_ne,row_order_zero] at he
  have hn := Polynomial.coeff_natTrailingDegree_ne_zero.mpr h.quintic.monic.border_ne
  rw [show (border G).natTrailingDegree = 1 by omega,border_coeff] at hn
  exact hn

omit [IsAlgClosed K] in
theorem Scene.physical (h : Scene P Q R f l J) :
    jac (phys 60 P) (phys 80 Q) = MvPolynomial.C (J/4)*x K^2 := by
  exact IntegralAxis.chart_source (p := 4) (by decide) (E := 60) (D := 80)
    h.low.bound h.high.bound h.gp h.gq (n := 127) h.data.equation rfl

def curve (F : K[X]) := x K*y K + vertical F

structure Physical (H T : Plane K) (F : K[X]) (J e : K) : Prop where
  degree : F.natDegree = 5
  jn : J ≠ 0
  en : e ≠ 0
  eqn : jac (curve F*H) (curve F*T+MvPolynomial.C e*H) = MvPolynomial.C J*x K^2

section
omit [CharZero K] [IsAlgClosed K]

private theorem change_column (P : Plane K) (b : K) (F : K[X]) :
    subst P (y K+MvPolynomial.C b) (vertical F) = vertical (F.comp (X+C b)) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,add_comp,map_add,hp,hq]
  | monomial i c =>
    simp only [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      map_mul,map_add,map_pow,vertical_C,vertical_X,subst_C,subst_y]

private theorem change_chart (ha : a ≠ 0) (hJ : J ≠ 0) (he : e ≠ 0) (hf : F.natDegree = 5)
    (hg : U = vertical F+MvPolynomial.C a*x K*y K+MvPolynomial.C b*x K)
    (hj : jac (U*H) (U*T+MvPolynomial.C e*H) = MvPolynomial.C J*x K^2) :
    ∃ H T F J e, Physical (K := K) H T F J e := by
  let w := -(b/a)
  let V := MvPolynomial.C a⁻¹*x K
  let W := y K+MvPolynomial.C w
  have ht : subst V W U = curve (F.comp (X+C w)) := by
    have hw : MvPolynomial.C w + MvPolynomial.C b*MvPolynomial.C a⁻¹ = (0:Plane K) := by
      rw [← map_mul,← map_add,show w+b*a⁻¹ = 0 by unfold w; rw [div_eq_mul_inv]; ring,map_zero]
    have hm : MvPolynomial.C a*MvPolynomial.C a⁻¹ = (1:Plane K) := by
      rw [← map_mul,mul_inv_cancel₀ ha,map_one]
    rw [hg,map_add,map_add,map_mul,map_mul,map_mul,subst_y,subst_x,subst_C,subst_C]
    dsimp only [V,W,curve]
    rw [change_column]
    linear_combination x K*(y K+MvPolynomial.C w)*hm + x K*hw
  have hd : jac V W = MvPolynomial.C a⁻¹ := by
    rw [show V = _ from rfl,show W = _ from rfl,jac_C_mul_left,jac_add_right,jac_C_right]
    simp [y]
  refine ⟨subst V W H,subst V W T,F.comp (X+C w),J*(a⁻¹)^3,e,?_,
    mul_ne_zero hJ (pow_ne_zero _ (inv_ne_zero ha)),he,?_⟩
  · rwa [natDegree_comp,natDegree_X_add_C,mul_one]
  have hm := jac_subst V W (U*H) (U*T+MvPolynomial.C e*H)
  rw [map_mul,map_add,map_mul,map_mul,ht,subst_C,hj,map_mul,map_pow,subst_C,subst_x,hd] at hm
  rw [hm,map_mul,map_pow]
  dsimp only [V]
  ring

end

theorem Fitted.physical (h : Fitted P Q R G f l J M o) :
    ∃ H T F J e, Physical (K := K) H T F J e := by
  obtain ⟨H,T,c,d,e,h₁⟩ := h.relations
  obtain ⟨F,hf,hg⟩ := h.quintic.band.quintic h.quintic.monic
  exact change_chart h.linear_ne (div_ne_zero h.data.jn (by norm_num : (4:K) ≠ 0)) h₁.ne hf hg
    (h₁.physical h.quintic.band h.toScene.physical)

end J2.Five400

module

public import J2.Five357.Correction
public import J2.Five357.Source

/-! # A quadratic and a quintic with a common prescribed Jacobian -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R A B : Plane K} {δ β J μ η ν : K}

private theorem depad (P Q : Plane K) (E F : ℕ) :
    localJac E F (x K^E*P) (x K^F*Q) = -x K^(E+F+1)*jac P Q := by
  have hr (P : Plane K) (E : ℕ) :
      radial E (x K^E*P) = -(x K*x K^E*pderiv 0 P) := by
    have hh := scaled_diff_pow (x K) 0 E
    rw [x,pderiv_X_self,mul_one] at hh
    rw [radial,pderiv_mul,Int.cast_natCast,x]
    linear_combination -P*hh
  rw [localJac,hr,hr,pderiv_mul,pderiv_mul,jac,pow_succ,pow_add]
  simp only [pderiv_pow,x,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),mul_zero]
  ring

private theorem transformed (hp : change μ η ν A = x K^21*P) (hq : change μ η ν B = x K^51*Q)
    (hj : localJac 21 51 A B = C (-J)*x K^70*quad δ) :
    jac P Q = C J*(turn μ η ν*turn (μ-δ) η ν) := by
  have hh := localJac_subst_y 21 51 A B (turn μ η ν)
  have ht : pderiv 1 (turn μ η ν) = x K^3 := by simp [turn,x,y]
  have hu : turn μ η ν-C δ*x K = turn (μ-δ) η ν := by
    rw [turn,turn,map_sub]
    ring
  unfold change at hp hq
  have hd : localJac 21 51 (x K^21*P) (x K^51*Q) = -x K^73*jac P Q := depad P Q 21 51
  rw [hp,hq,hj,hd,ht,map_mul,map_mul,map_pow,subst_C,map_neg,subst_x,quad,map_mul,
    map_sub,map_mul,subst_y,subst_C,subst_x,hu] at hh
  apply mul_left_cancel₀ (pow_ne_zero 73 (show x K ≠ 0 from X_ne_zero _))
  linear_combination -hh

structure Frame (P Q : Plane K) (η u v ν J : K) : Prop where
  first : Bound (dir 3 1) P 7
  second : Bound (dir 3 1) Q 17
  left : entry P 0 7 ≠ 0
  right : entry Q 0 17 ≠ 0
  unit : ν ≠ 0
  nz : J ≠ 0
  low : entry P 2 0 = 0
  link : entry P 1 0 = η*entry P 2 1
  equation : jac P Q = C J*(turn u η ν*turn v η ν)

theorem Input.frame [CharZero K] [IsAlgClosed K] (h : Input P Q R β J) :
    ∃ U V η u v ν, Frame U V η u v ν J := by
  obtain ⟨P,Q,R,δ,g,hp,hq⟩ := h.support
  obtain ⟨a,b,hl,hr⟩ := g.light
  obtain ⟨A,hA⟩ := pull hp
  obtain ⟨B,hB⟩ := pull hq
  have hn := neg_ne_zero.mpr (inv_ne_zero g.nz)
  have ht := projected_order δ a b g.nz
  obtain ⟨U,hU⟩ := hA.regular hp.degree hl hn ht
  obtain ⟨V,hV⟩ := hB.regular hq.degree hr hn ht
  have ha := hA.weight (r := 7) hp.degree g.terminal.first
  have hb := hB.weight (r := 17) hq.degree g.terminal.second
  have hv : idx 0 (2*51) ∈ Q.support := by
    apply mem_support_iff.mpr
    rw [← border_coeff,g.data.second]
    have hd := g.data.monic.pow 17
    rw [← show ((Polynomial.X^5*(Polynomial.X+Polynomial.C β))^17).natDegree = 2*51 by
      rw [Polynomial.natDegree_pow,g.data.degree],Polynomial.coeff_natDegree,hd.leadingCoeff]
    exact one_ne_zero
  obtain ⟨h₀,h₁⟩ := correction ha (hA.first_degree g.terminal.first) hU
  exact ⟨_,_,_,_,_,_,change_weight ha hU,change_weight hb hV,
    change_top ha (hA.nonzero hp.degree g.guide.2.vertex) hU,
    change_top hb (hB.nonzero hq.degree hv) hV,hn,g.data.jn,h₀,h₁,
    transformed hU hV (hA.source hB hp.degree hq.degree g.data.equation)⟩

end J2.Five357

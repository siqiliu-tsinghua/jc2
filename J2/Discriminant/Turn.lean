module

public import J2.Discriminant.Bounds

/-! # The reflected source at the simple satellite -/

@[expose] public section
noncomputable section
namespace J2.Discriminant
open Residue OneFortyFour TwoRoots

variable {K : Type*} [Field K] {P Q F G U V H : Plane K} {z a b α β J : K}
  {r s n m i d e k l q : ℕ}

open MvPolynomial Moment
variable {u L c : K}

def atInfinity (u L a c J : K) :=
  C (-J)*(y K^4+x K*(C u*y K^3-C L*y K^2+C (a*c)*y K+C a))

theorem reflect (hp : Bound (axis 0) P 2) (hq : Bound (axis 0) Q 3)
    (h : localJac 2 3 P Q = target u L a c J) :
    jac (reindex (axis 0) 2 1 P) (reindex (axis 0) 3 1 Q) =
      C J*(x K^4*y K+C u*x K^3-C L*x K^2+C (a*c)*x K+C a) := by
  have hw : axis 0 = inward 0 (-1) := by funext i; fin_cases i <;> decide
  rw [hw] at hp hq ⊢
  have ht := reindex_inward hp hq 2 3
  have he : target u L a c J =
      C J*(x K^0*y K^1) + C (J*u)*(x K^1*y K^0) - C (J*L)*(x K^2*y K^0) +
      C (J*(a*c))*(x K^3*y K^0) + C (J*a)*(x K^4*y K^0) := by
    rw [target_eq]; simp; ring
  rw [h,he,Int.cast_neg,Int.cast_one,neg_one_mul,neg_one_mul,neg_one_mul,map_neg,map_add,map_add,map_sub,map_add,
    reindex_xy,reindex_xy,reindex_xy,reindex_xy,reindex_xy] at ht
  norm_num [localJac,radial] at ht
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  rw [jac]
  simp only [map_mul] at ht ⊢
  linear_combination -ht

theorem Rows.turn_source (h : Rows P Q J u L a c) :
    localJac 8 12 (Moment.turn 2 8 P) (Moment.turn 3 12 Q) =
      x K^18 * atInfinity u L a c J := by
  have hj := reflect h.small.left h.big.left h.source
  have hu := reindex_y (w := axis 0) 2 h.small.right
  have hv := reindex_y (w := axis 0) 3 h.big.right
  have hr := hu.reindex_bracket hv 0 0 0
  simp only [zero_add,axis,zero_ne_one,ite_false,sub_zero] at hr
  have he : localJac 8 12 (Moment.turn 2 8 P) (Moment.turn 3 12 Q) =
      reindex (axis 1) 20 0 (-(y K)*jac (reindex (axis 0) 2 1 P) (reindex (axis 0) 3 1 Q)) := by
    refine hr.trans ?_
    congr 1
    simp [weightedEuler,axis,jac]
    ring
  rw [he,hj,show -(y K)*(C J*(x K^4*y K+C u*x K^3-C L*x K^2+C (a*c)*x K+C a)) =
    monomial (idx 4 2) (-J)+monomial (idx 3 1) (-J*u) - monomial (idx 2 1) (-J*L)+
    monomial (idx 1 1) (-J*(a*c))+monomial (idx 0 1) (-J*a) by simp [monomial_pair]; ring,
    map_add,map_add,map_sub,map_add,reindex_term,reindex_term,reindex_term,reindex_term,reindex_term]
  norm_num [atInfinity]
  ring

theorem degree (h : Bound (axis 1) P n) (hi : entry P i n ≠ 0) :
    (coeffX P i).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [coeffX_coeff]; exact hi)
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff,← slice_coeff,h.slice_zero (by omega),Polynomial.coeff_zero]

open Light
variable [CharZero K] [IsAlgClosed K]

theorem Rows.deep (h : Rows P Q J u L a c) :
    ∃ p : Polynomial K, Deep 4 8 (subst (x K) (y K+along p) (Moment.turn 2 8 P)) := by
  let A := Moment.turn 2 8 P
  let B := Moment.turn 3 12 Q
  have hA : entry A 0 2 ≠ 0 := (h.small.read (by decide : 0+2=2) (by decide : 8+0=8)).trans_ne h.a₈
  have hB : entry B 0 3 ≠ 0 := (h.big.read (by decide : 0+3=3) (by decide : 12+0=12)).trans_ne h.b₁₂
  have hz : (border A).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,border_coeff]
    exact (h.small.read (by decide : 2+0=2) (by decide : 8+0=8)).trans_ne h.d₈
  have hn : border A ≠ 0 := by intro hh; simp [hh] at hz
  have hm : border B ≠ 0 := by
    rw [entry,← border_coeff] at hB
    intro hh; simp [hh] at hB
  have hd : (border A).natDegree = 2 := by
    simpa only [coeffX_zero] using degree (turn_bound 2 8 P).right hA
  have ht : RowRel 8 12 (border A) (border B) := by
    have hi := congrArg border h.turn_source
    rw [border_localJac,map_mul,map_pow,border_x,zero_pow (by decide : 18 ≠ 0),zero_mul] at hi
    unfold RowRel A B
    linear_combination hi
  obtain ⟨z,hz'⟩ := IsAlgClosed.exists_root (border A)
    (by rw [Polynomial.degree_eq_natDegree hn,hd]; decide)
  have ho := ht.orders (by decide) hn hm (by omega) z
  have he := order_le_degree (border A) z
  have hp := (Polynomial.rootMultiplicity_pos hn).mpr hz'
  have hu : z ≠ 0 := by intro hx; subst z; exact hz hz'
  have hw := row_center_starts hn (show (border A).rootMultiplicity z = 2 by omega)
  have hj : localJac 8 12 (center z A) (center z B) =
      x K^18 * center z (atInfinity u L a c J) := by
    unfold A B
    rw [center,localJac_subst_y,h.turn_source]
    simp [y]
  obtain ⟨U,path,_,hb⟩ := GD.unit_lower (E := 8) (F := 12) (c := 2)
    hw (by decide) (by decide) hj (by simp [center,atInfinity,h.jn,hu]) (by decide +kernel)
  obtain ⟨p,_,rfl⟩ := arc path
  exact ⟨p,weaken hb (by decide : 0 < 2) (by decide : 1*8 ≤ 4*2)⟩

end J2.Discriminant

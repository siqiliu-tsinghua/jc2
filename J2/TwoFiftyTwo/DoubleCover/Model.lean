module

public import J2.TwoFiftyTwo.DoubleCover.Input

/-! # The sparse six and nine degree system for the ninefold point -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open MvPolynomial Cover OneForty OneNinetySix

variable {K : Type*} [Field K] {P Q H : Plane K} {z a t b c d J D E : K}

/-- Reciprocal tables with the three lower coefficients of the source
recorded in the same coordinates as the leading forms. -/
structure Model (P Q : Plane K) (c d t D E J : K) : Prop where
  left : Shape P 6 c d
  right : Shape Q 9 c d
  low : Bound (inward 2 1) P (-4)
  high : Bound (inward 2 1) Q (-5)
  corner : entry P 0 2 ≠ 0
  jn : J ≠ 0
  en : E ≠ 0
  source : localJac 6 9 P Q = C J*x K^4*(drift t c d^2+C D*x K^8+C E*x K^9)

theorem band {e k : ℕ} (h : Region P e)
    (hl : ∀ i j : ℕ, 4*i ≤ e+j → k+2*i ≤ e+j) (t c d : K) :
    Bound (inward 2 1) (moved t c d e P) (-(k:ℤ)) := by
  have hx : Bound (inward 2 1) (flip 4 e P) (-(k:ℤ)) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := reindex_hit hm
    have ht := h.bound n hn
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr ht)]
    rw [flipDir,wt_mixed] at ht ⊢
    have := hl (n 0) (n 1) (by omega)
    omega
  apply hx.subst (bound_x _ _)
  exact (((bound_y _ _).sub ((((bound_x _ _).pow 4).C_mul _).mono (by decide))).add
    ((((bound_x _ _).pow 3).C_mul _).mono (by decide))).add
    ((((bound_x _ _).pow 2).C_mul _).mono (by decide))

variable [CharZero K]

theorem Input.flip_source (h : Input P Q a t b c d J) :
    localJac 6 9 (flip 4 6 (result a t b 6 P)) (flip 4 9 (result a t b 9 Q)) =
      C (-J/(2:ℕ))*x K^4*(x K^9+C (β a b)*x K^8+C (a^2)⁻¹*y K^2) := by
  have he := reindex_mixed (h.left.region h.an (by decide)).bound
    (h.right.region h.an (by decide)).bound
  let j := -J/(2:ℕ)
  have hm : -((-1:ℤ):Plane K)*y K*jac (result a t b 6 P) (result a t b 9 Q) =
      monomial (idx 0 2) j + monomial (idx 0 1) (j*β a b) +
      monomial (idx 2 1) (j*(a^2)⁻¹) := by
    rw [h.source,monomial_pair,monomial_pair,monomial_pair]
    simp only [j,offset,idx_left,idx_right,map_mul,Int.cast_neg,Int.cast_one]
    ring
  rw [hm,map_add,map_add,reindex_term,reindex_term,reindex_term] at he
  refine he.trans ?_
  simp only [wt_mixed,idx_left,idx_right]
  change C j*(x K^13*y K^0)+C (j*β a b)*(x K^12*y K^0)+C (j*(a^2)⁻¹)*(x K^4*y K^2) = _
  rw [map_mul,map_mul,pow_zero]
  unfold j
  ring

theorem Input.model (h : Input P Q a t b c d J) :
    ∃ (F G : Plane K) (u v w D E j : K), Model F G u v w D E j := by
  obtain ⟨r,U,V,L,hv⟩ := Sixfold.Last.prepare a t b c d 2
  let k := Sixfold.Last.tail a t b c d
  let A := a^2
  have hn : A ≠ 0 := pow_ne_zero _ h.an
  have hf := h.left.shape h.an (by decide) hv
  have hg := h.right.shape h.an (by decide) hv
  have hp := h.left.region h.an (by decide)
  have hq := h.right.region h.an (by decide)
  refine ⟨_,_,c,k,t,β a b*A,A,(-J/(2:ℕ))*A⁻¹,hf,hg,
    band hp (k := 4) (by intros; omega) _ _ _,band hq (k := 5) (by intros; omega) _ _ _,
    ?_,by simp [h.jn,hn],hn,?_⟩
  · have hb : border (moved t c k 6 (result a t b 6 P)) =
        border (flip 4 6 (result a t b 6 P)) := by simp [moved,drift,border_subst]
    rw [entry,← border_coeff,hb,border_coeff,← entry,entry_flip hp.bound (j := 2) rfl]
    exact h.corner
  have hD : pderiv 1 (drift t c k) = 1 := by simp [drift,x,y]
  rw [moved,moved,localJac_subst_y,hD,mul_one,h.flip_source]
  simp only [map_mul,map_add,map_pow,subst_x,subst_y,subst_C]
  have hc : C A⁻¹*C A = (1:Plane K) := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  change C (-J/(2:ℕ))*x K^4*(x K^9+C (β a b)*x K^8+C A⁻¹*drift t c k^2) = _
  linear_combination -(C (-J/(2:ℕ))*x K^4*(x K^9+C (β a b)*x K^8))*hc

theorem model [IsAlgClosed K] (h : Branch P Q H z 84 2 3 63 21 7 2 21 5 9) :
    ∃ (F G : Plane K) (u v w D E j : K), Model F G u v w D E j := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := input h
  exact g.model

end J2.TwoFiftyTwo.DoubleCover

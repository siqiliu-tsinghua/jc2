module

public import J2.DoubleNine.Leading

/-! # A normalized pair of degrees nine and twelve with a quadratic source -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open MvPolynomial Cover OneForty OneNinetySix

variable {K : Type*} [Field K] {P Q H : Plane K} {z a t b c d J D E : K} {L : Polynomial K}

structure Model (P Q : Plane K) (L : Polynomial K) (c d : K) : Prop where
  left : Shape P 9 c d
  right : Shape Q 12 c d
  marks : ∃ u v : K, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
    L = (Polynomial.X-Polynomial.C u)*(Polynomial.X-Polynomial.C v)
  clock : ∃ S, Clock 11 3 (Polynomial.X * Polynomial.expand K 4 L) S 1
  top : border P = (Polynomial.X*L)^3
  next : border Q = (Polynomial.X*L)^4
  source : ∃ (W : Plane K) (j : K), j ≠ 0 ∧ localJac 9 12 P Q = x K^10*W ∧
    border W = Polynomial.C j*Polynomial.X^2

variable [CharZero K]

theorem Input.flip_source (h : Input P Q L a t b c d J) :
    localJac 9 12 (flip 4 9 (result a t b 9 P)) (flip 4 12 (result a t b 12 Q)) =
      C (-J/(2:ℕ))*x K^10*(x K^9+C (β a b)*x K^8+C (a^2)⁻¹*y K^2) := by
  have he := reindex_mixed (h.left.region h.an (by decide)).bound
    (h.right.region h.an (by decide)).bound
  let j := -J/(2:ℕ)
  have hm : -((-1:ℤ):Plane K)*y K*jac (result a t b 9 P) (result a t b 12 Q) =
      monomial (idx 0 2) j + monomial (idx 0 1) (j*β a b) +
      monomial (idx 2 1) (j*(a^2)⁻¹) := by
    rw [h.source,monomial_pair,monomial_pair,monomial_pair]
    simp only [j,offset,idx_left,idx_right,map_mul,Int.cast_neg,Int.cast_one]
    ring
  rw [hm,map_add,map_add,reindex_term,reindex_term,reindex_term] at he
  refine he.trans ?_
  simp only [wt_mixed,idx_left,idx_right]
  change C j*(x K^19*y K^0)+C (j*β a b)*(x K^18*y K^0)+C (j*(a^2)⁻¹)*(x K^10*y K^2) = _
  rw [map_mul,map_mul,pow_zero]
  unfold j
  ring

theorem Input.model (h : Input P Q L a t b c d J) :
    ∃ (F G : Plane K) (u v : K), Model F G L u v := by
  obtain ⟨r,U,V,Z,hv⟩ := Sixfold.Last.prepare a t b c d 2
  let k := Sixfold.Last.tail a t b c d
  have hf := h.left.shape h.an (by decide) hv
  have hg := h.right.shape h.an (by decide) hv
  obtain ⟨α,hα,hp⟩ := h.top
  obtain ⟨β,hβ,hq⟩ := h.next
  let v := a*factor a^4
  let p := (α*factor a^9)⁻¹
  let q := (β*factor a^12)⁻¹
  have hv' : v ≠ 0 := mul_ne_zero h.an (pow_ne_zero _ (factor_ne h.an))
  have hp' : p ≠ 0 := inv_ne_zero (mul_ne_zero hα (pow_ne_zero _ (factor_ne h.an)))
  have hq' : q ≠ 0 := inv_ne_zero (mul_ne_zero hβ (pow_ne_zero _ (factor_ne h.an)))
  refine ⟨_,_,_,_,hf.scale 1 hv' hp',hg.scale 1 hv' hq',h.marks,h.clock,
    read_top h.left h.an rfl hf hα hp (by decide : 0 < 3),
    read_top h.right h.an rfl hg hβ hq (by decide : 0 < 4),?_⟩
  have hd : pderiv 1 (drift t c k) = 1 := by simp [drift,x,y]
  let f := subst (C (1:K)*x K) (C v*y K)
  refine ⟨C (p*q*v*(-J/(2:ℕ))) * f (x K^9+C (OneForty.β a b)*x K^8+
    C (a^2)⁻¹*drift t c k^2),p*q*v*(-J/(2:ℕ))*(a^2)⁻¹*v^2,
    by simp [hp',hq',hv',h.an,h.jn],?_,?_⟩
  · change localJac 9 12 (dilate 1 v p (moved t c k 9 _)) (dilate 1 v q (moved t c k 12 _)) = _
    rw [localJac_dilate_eq,moved,moved,localJac_subst_y,hd,mul_one,h.flip_source]
    simp only [f,map_mul,map_add,map_pow,subst_C,subst_x,subst_y,map_one]
    ring
  · simp [f,drift]
    ring

theorem model [IsAlgClosed K] (h : Branch P Q H z 84 3 4 63 21 7 2 21 5 9) :
    ∃ (F G : Plane K) (L : Polynomial K) (u v : K), Model F G L u v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,g⟩ := input h
  obtain ⟨F,G,u,v,h'⟩ := g.model
  exact ⟨_,_,_,_,_,h'⟩

end J2.DoubleNine

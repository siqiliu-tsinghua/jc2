module

public import J2.Sixfold.Last.Reverse
public import J2.Check.Face

/-! # The coefficient conditions for the quartic and sextic -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Last
open MvPolynomial TwoRoots Cover OneForty

variable {K : Type*} [Field K] {P Q : Plane K} {a t u c d J : K} {e : ℕ}

def silent (i j : ℕ) : Prop := 3 < j ∨ (j = 3 ∧ i ≠ 6) ∨ (i = 14 ∧ j = 2)
instance (i j : ℕ) : Decidable (silent i j) := by unfold silent; infer_instance

structure Shape (P : Plane K) (e : ℕ) : Prop where
  low : Bound (inward 3 1) P (-(↑(e*3:ℕ):ℤ))
  high : Bound (dir 1 2) P (↑(e*4:ℕ))
  first : entry P 0 e ≠ 0
  last : entry P 0 (e*2) ≠ 0

def det (P Q : Plane K) := y K*localJac 8 12 P Q

structure Pair (P Q : Plane K) : Prop where
  left : Shape P 2
  right : Shape Q 3
  zero : ∀ i j, silent i j → entry (det P Q) i j = 0
  first : entry (det P Q) 6 3 ≠ 0
  last : entry (det P Q) 17 1 ≠ 0

theorem Shape.scale (h : Shape P e) (ha : a ≠ 0) (ht : t ≠ 0) : Shape (dilate 1 t a P) e := by
  refine ⟨h.low.dilate _ _ _,h.high.dilate _ _ _,?_,?_⟩
  · simp [entry_dilate,ha,ht,h.first]
  · simp [entry_dilate,ha,ht,h.last]

theorem Pair.scale (h : Pair P Q) (ha : a ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    Pair (dilate 1 t a P) (dilate 1 t c Q) := by
  have he : det (dilate 1 t a P) (dilate 1 t c Q) = dilate 1 t (a*c) (det P Q) := by
    rw [det,dilate,dilate,localJac_scale,dilate,det,map_mul (subst _ _),subst_y]
    simp [localJac,radial,pderiv_subst,x,y,map_ofNat]
    ring
  refine ⟨h.left.scale ha ht,h.right.scale hc ht,fun i j hs => ?_,?_,?_⟩
  · rw [he,entry_dilate,h.zero i j hs,mul_zero]
  · simp [he,entry_dilate,ha,hc,ht,h.first]
  · simp [he,entry_dilate,ha,hc,ht,h.last]

theorem flip_source [CharZero K] (h : ThirdInput P Q a c d J t u) :
    localJac 8 12 (flip 2 (out a t u 2 P)) (flip 3 (out a t u 3 Q)) =
      C (-J/(2:ℕ)) * (x K^17 + C (β a u)*x K^16 + C (a^2)⁻¹*(x K^6*y K^2)) := by
  have he := reindex_mixed (high h.first) (high h.second)
  let b := -J/(2:ℕ)
  have hm : -((-1:ℤ):Plane K)*y K*jac (out a t u 2 P) (out a t u 3 Q) =
      monomial (idx 0 2) b + monomial (idx 0 1) (b*β a u) +
      monomial (idx 2 1) (b*(a^2)⁻¹) := by
    rw [h.eq,monomial_pair,monomial_pair,monomial_pair]
    simp only [b,offset,idx_left,idx_right,map_mul,Int.cast_neg,Int.cast_one]
    ring
  rw [hm,map_add,map_add,reindex_term,reindex_term,reindex_term] at he
  refine he.trans ?_
  simp only [wt_mixed,idx_left,idx_right]
  change C b*(x K^17*y K^0)+C (b*β a u)*(x K^16*y K^0)+
    C (b*(a^2)⁻¹)*(x K^6*y K^2) = _
  rw [map_mul,map_mul,pow_zero]
  unfold b
  ring

end J2.Sixfold.Last

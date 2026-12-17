module

public import J2.DoubleFive.Input
public import J2.Sixfold.Last.Source

/-! # Both lower bounds at the light root and the source through order 32 -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open MvPolynomial TwoRoots Cover OneForty Sixfold Sixfold.Last

variable {K : Type*} [Field K] {P Q : Plane K} {a t u c d J : K} {e : ℕ}

theorem lower_deep (h : Double P e) (hd : Bound (dir 5 (-4)) P e) (t c d : K) :
    Bound (inward 15 4) (subst (x K) (shiftY 3 (-d)) (moved t c d e P)) (-(↑(e*15:ℕ):ℤ)) := by
  have he : subst (x K) (shiftY 3 (-d)) (moved t c d e P) =
      subst (x K) (y K - C t*x K^5 + C c*x K^4) (flip e P) := by
    simp only [moved,drift,shiftY,subst_subst,map_add,map_sub,map_mul,map_neg,map_pow,
      subst_x,subst_y,subst_C]
    congr 2
    ring
  have hb : Bound (inward 15 4) (flip e P) (-(↑(e*15:ℕ):ℤ)) := by
    intro m hm
    obtain ⟨l,hl,rfl⟩ := reindex_hit hm
    have hh := hd _ hl
    rw [wt_dir] at hh
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (high h _ hl)),
      w,wt_mixed]
    omega
  rw [he]
  apply hb.subst (bound_x _ _)
  exact ((bound_y _ _).sub ((((bound_x _ _).pow 5).C_mul _).mono (by decide))).add
    ((((bound_x _ _).pow 4).C_mul _).mono (by decide))

structure Raw (P Q : Plane K) (δ J : K) : Prop where
  left : Shape P 5
  right : Shape Q 6
  first : Bound (inward 15 4) (subst (x K) (shiftY 3 δ) P) (-75)
  second : Bound (inward 15 4) (subst (x K) (shiftY 3 δ) Q) (-90)
  jn : J ≠ 0
  source : ∃ W : Plane K, localJac 20 24 P Q = x K^30*(C J*y K^2 + x K^3*W)

variable [CharZero K]

theorem eq (h : Input P Q a c d J t u) :
    jac (out a t u 5 P) (out a t u 6 Q) = C (-J/(2:ℕ))*offset a u := by
  have hh := h.left.cover.source h.right.cover (by decide) h.eqn (j := 1) rfl
  have hc : jac (x K+C t) (offset a u) = 1 := by simp [jac,offset,x,y]
  rw [out,out,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y]

theorem flip_source (h : Input P Q a c d J t u) :
    localJac 20 24 (flip 5 (out a t u 5 P)) (flip 6 (out a t u 6 Q)) =
      C (-J/(2:ℕ)) * (x K^41 + C (β a u)*x K^40 + C (a^2)⁻¹*(x K^30*y K^2)) := by
  have he := reindex_mixed (high h.first) (high h.second)
  let b := -J/(2:ℕ)
  have hm : -((-1:ℤ):Plane K)*y K*jac (out a t u 5 P) (out a t u 6 Q) =
      monomial (idx 0 2) b + monomial (idx 0 1) (b*β a u) +
      monomial (idx 2 1) (b*(a^2)⁻¹) := by
    rw [eq h,monomial_pair,monomial_pair,monomial_pair]
    simp only [b,offset,idx_left,idx_right,map_mul,Int.cast_neg,Int.cast_one]
    ring
  rw [hm,map_add,map_add,reindex_term,reindex_term,reindex_term] at he
  refine he.trans ?_
  simp only [wt_mixed,idx_left,idx_right]
  change C b*(x K^41*y K^0)+C (b*β a u)*(x K^40*y K^0)+
    C (b*(a^2)⁻¹)*(x K^30*y K^2) = _
  rw [map_mul,map_mul,pow_zero]
  unfold b
  ring

theorem make (h : Input P Q a c d J t u) : ∃ (F G : Plane K) (δ j : K), Raw F G δ j := by
  obtain ⟨r,U,V,L,ht⟩ := prepare a t u c d
  let k := tail a t u c d
  have hp : Shape (moved t c k 5 (out a t u 5 P)) 5 :=
    ⟨lower h.first t c k,ht.upper h.left h.first,
      by rw [entry_moved h.first (j := 5) (by decide)]; exact h.first.first,
      by rw [entry_moved h.first (j := 30) (by decide)]; exact h.first.last⟩
  have hq : Shape (moved t c k 6 (out a t u 6 Q)) 6 :=
    ⟨lower h.second t c k,ht.upper h.right h.second,
      by rw [entry_moved h.second (j := 6) (by decide)]; exact h.second.first,
      by rw [entry_moved h.second (j := 36) (by decide)]; exact h.second.last⟩
  let L := (a^2)⁻¹
  let b := -J/(2:ℕ)
  let R := -C t*x K^2+C c*x K+C k
  refine ⟨_,_,-k,b*L,hp,hq,lower_deep h.first h.lower t c k,
    lower_deep h.second h.upper t c k,by simp [b,L,h.jn,h.an],
    C b*(x K^8+C (β a u)*x K^7+C L*R*(2*y K+x K^3*R)),?_⟩
  have hD : pderiv 1 (drift t c k) = 1 := by simp [drift,x,y]
  rw [moved,moved,localJac_subst_y,hD,mul_one,flip_source h]
  simp only [map_mul,map_add,map_pow,subst_x,subst_y,subst_C]
  dsimp only [drift,R,b,L]
  ring

end J2.DoubleFive

module

public import J2.Sixfold392.Window

/-! # Two bounded rows and their exact source on the reciprocal chart -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α : K} {e i j k l m n r : ℕ}

open TwoRoots Cover Sixfold.Last Cluster

theorem flip_source [CharZero K] (h : Input 6 P Q a c d J)
    (hp : Window (out a t u 6 P) 6) (hq : Window (out a t u 7 Q) 7) :
    localJac 24 28 (flip 6 (out a t u 6 P)) (flip 7 (out a t u 7 Q)) =
      C (-J/(2:ℕ)) * (x K^49 + C (β a u)*x K^48 + C (a^2)⁻¹*(x K^38*y K^2)) := by
  have he := reindex_mixed (Last.high hp.toDouble) (Last.high hq.toDouble)
  let b := -J/(2:ℕ)
  have hm : -((-1:ℤ):Plane K)*y K*jac (out a t u 6 P) (out a t u 7 Q) =
      monomial (idx 0 2) b + monomial (idx 0 1) (b*β a u) +
      monomial (idx 2 1) (b*(a^2)⁻¹) := by
    rw [h.eq,monomial_pair,monomial_pair,monomial_pair]
    simp only [b,offset,idx_left,idx_right,map_mul,Int.cast_neg,Int.cast_one]
    ring
  rw [hm,map_add,map_add,reindex_term,reindex_term,reindex_term] at he
  refine he.trans ?_
  simp only [wt_mixed,idx_left,idx_right]
  change C b*(x K^49*y K^0)+C (b*β a u)*(x K^48*y K^0)+
    C (b*(a^2)⁻¹)*(x K^38*y K^2) = _
  rw [map_mul,map_mul,pow_zero]
  unfold b
  ring

structure Row (P : Plane K) (e : ℕ) (d : K) : Prop where
  low : Bound (inward 3 1) P (-(↑(e*3:ℕ):ℤ))
  deep : Bound (inward 19 5) (subst (x K) (y K-C d*x K^3) P) (-(↑(e*19:ℕ):ℤ))
  high : Bound (dir 1 2) P (↑(e*4:ℕ))
  first : entry P 0 e ≠ 0
  last : entry P 0 (e*2) ≠ 0

theorem Window.row (h : Window P e) (t c d : K)
    (hh : Bound (dir 1 2) (moved t c d e P) (↑(e*4:ℕ))) : Row (moved t c d e P) e d :=
  ⟨Last.lower h.toDouble t c d,h.lower t c d,hh,
   by rw [entry_moved h.toDouble (j := e) (by omega)]; exact h.first,
   by rw [entry_moved h.toDouble (j := e*6) (by omega)]; exact h.last⟩

structure Table (P Q : Plane K) (d : K) : Prop where
  left : Row P 6 d
  right : Row Q 7 d
  eqn : ∃ L A B t c : K, L ≠ 0 ∧ A ≠ 0 ∧
    localJac 24 28 P Q =
      C L * (x K^49 + C B*x K^48 + C A*(x K^38*drift t c d^2))

theorem Input.table [CharZero K] [IsAlgClosed K] (h : Input 6 P Q a c d J) :
    ∃ U V : Plane K, ∃ k : K, Table U V k := by
  obtain ⟨t,u,f⟩ := h.fork
  have g := fixed f.zero ((grid_one _).zero_child f.tie.first)
  have hp := window h.left h.an (by decide) (stronger f.tie.first f.zero.first g.first)
  have hq := window h.right h.an (by decide) (stronger f.tie.second f.zero.second g.second)
  obtain ⟨r,U,V,L,ht⟩ := prepare a t u c d
  let k := tail a t u c d
  refine ⟨_,_,k,hp.row t c k (ht.upper h.left hp.toDouble),
    hq.row t c k (ht.upper h.right hq.toDouble),-J/(2:ℕ),(a^2)⁻¹,β a u,t,c,
    by simp [h.jn],by simp [h.an],?_⟩
  have hD : pderiv 1 (drift t c k) = 1 := by simp [drift,x,y]
  rw [moved,moved,localJac_subst_y,hD,mul_one,flip_source h hp hq]
  simp only [map_mul,map_add,map_pow,subst_x,subst_y,subst_C]


end J2.Sixfold392

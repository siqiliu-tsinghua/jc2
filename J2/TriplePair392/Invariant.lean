module

public import J2.TriplePair392.Bridge

/-! # From symmetric arrays to invariant planes -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted

variable {p : Row K} {s : Site} {l' : List Site}

private theorem term_mirror (hs : s ∈ sites e) (he : p s.1 (-s.2) = p s.1 s.2) :
    mirror (term e p s) = term e p (flipSite s) := by
  have hm := (fits_site hs).1
  have hn : Even (s.1 + (east (e*4+s.1) s.2 + west (e*4+s.1) s.2)) :=
    Nat.even_iff.mpr (by omega)
  have ha : east (e*4+s.1) (-s.2) = west (e*4+s.1) s.2 := by unfold east west; omega
  have hb : west (e*4+s.1) (-s.2) = east (e*4+s.1) s.2 := by unfold east west; omega
  have ht : (-1:Plane K)^s.1 * ((-1:Plane K)^east (e*4+s.1) s.2 *
      (-1:Plane K)^west (e*4+s.1) s.2) = 1 := by rw [← pow_add,← pow_add,hn.neg_one_pow]
  simp only [mirror,term,flipSite,W,star,map_mul,map_pow,map_sub,map_add,map_one,
    vertical_X,vertical_C,subst_C,subst_x,subst_y,ha,hb,he]
  rw [show -y K+1 = -(y K-1) by ring,show -y K-1 = -(y K+1) by ring,
    neg_pow (y K-1),neg_pow (y K+1),neg_pow]
  conv_rhs => lhs; rw [← one_mul (x K^s.1),← ht]
  ring

theorem EvenRow.invariant (h : EvenRow l' p) (hs : sites e = l')
    (hg : (l'.map flipSite).Perm l') :
    mirror (plane e p l') = plane e p l' := by
  rw [plane,map_list_sum,← (hg.map (term e p)).sum_eq,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro z hz
  exact term_mirror (by rw [hs]; exact hz) (h _ hz)

theorem mirror_dx (P : Plane K) : pderiv 0 (mirror P) = - mirror (pderiv 0 P) := by
  simp [mirror,pderiv_subst,x,y]

theorem mirror_quad (K : Type*) [Field K] :
    mirror (vertical (quad K)) = vertical (quad K) := by
  simp [mirror,quad]

theorem op_mirror (h : mirror P = P) (g : mirror Q = Q) :
    mirror (op P Q) = op P Q := by
  have hh : mirror (jac P Q) = jac P Q := by
    have he := jac_subst (-x K) (-y K) P Q
    rw [← mirror,h,g] at he
    simpa [jac,x,y] using he.symm
  have hd {A : Plane K} (ha : mirror A = A) : mirror (pderiv 0 A) = -pderiv 0 A := by
    rw [← neg_eq_iff_eq_neg,← mirror_dx,ha]
  rw [op,map_sub,map_mul,map_mul,map_ofNat,show mirror (y K) = -y K from subst_y _ _,
    map_sub,map_mul,map_mul,map_mul,map_mul,map_ofNat,map_ofNat,hd h,hd g,h,g,
    map_mul,hh,mirror_quad]
  ring

end J2.TriplePair392

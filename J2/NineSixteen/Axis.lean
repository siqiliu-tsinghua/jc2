module

public import J2.NineSixteen.Input
public import J2.Twelve375.Axis
public import J2.Local.Unpad

/-! # The reflected polynomials of ordinary degrees nine and sixteen -/

@[expose] public section
noncomputable section
namespace J2.NineSixteen
open MvPolynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R S T : Plane K} {a b c d z J v w u β : K}
    {f g L F D A : Polynomial K} {i j k l n m e r s : ℕ}

open Twelve375 (Jet)

/-- The variable at the reflected end and the five coefficients of its displacement. -/
def move (t : Jet K) :=
  y K + C t.a*x K^3 + C t.b*x K^5 + C t.c*x K^7 + C t.d*x K^9 + C t.e*x K^11

def project (e : ℕ) (P : Plane K) :=
  reindex (dir 2 11) (↑(11*e:ℕ)) 1 (turn (↑(e*5:ℕ)) P)

def out (t : Jet K) (e : ℕ) (P : Plane K) :=
  subst (x K) (move t) (project e P)

theorem Side.cap (h : Side e P) :
    Bound (dir 2 11) (turn (↑(e*5:ℕ)) P) (↑(11*e:ℕ)) := by
  intro d hd
  obtain ⟨m,hm,rfl⟩ := turn_hit hd
  have ht := h.bound _ hm
  have hs := h.low _ hm
  rw [wt_ordinary,degree_pair] at ht
  rw [wt_inward] at hs
  rw [wt_dir,idx_left,idx_right,wt_ordinary,degree_pair]
  omega

theorem curve_bound (t : Jet K) : Bound (dir 2 1) t.curve 11 := by
  have hx := bound_x K (dir 2 1)
  have hy := bound_y K (dir 2 1)
  unfold Jet.curve Jet.initial
  simp only [map_add,map_mul,map_pow,along_C,along_X]
  refine (((hx.pow 5).mul hy).mono (by decide)).add ?_
  exact (((((bound_C _ t.e).mono (by decide)).add (((hx.pow 1).C_mul t.d).mono
    (by decide))).add (((hx.pow 2).C_mul t.c).mono (by decide))).add
    (((hx.pow 3).C_mul t.b).mono (by decide))).add (((hx.pow 4).C_mul t.a).mono (by decide))

theorem lift_curve (t : Jet K) : reindex (dir 2 1) 11 1 t.curve = move t := by
  have hh (i : ℕ) (u : K) : reindex (dir 2 1) 11 1 (C u*x K^i) =
      C u*x K^(11-2*i) := by
    simpa [show (11-(i:ℤ)*2).toNat = 11-2*i by omega] using reindex_xy (dir 2 1) 11 i 0 u
  have hv : reindex (dir 2 1) 11 1 (x K^5*y K) = y K := by
    simpa using reindex_xy (dir 2 1) 11 5 1 (1:K)
  simp only [Jet.curve,Jet.initial,map_add,map_mul,map_pow,along_X,along_C,hv,hh,reindex_C,move]
  norm_num
  ring

theorem Side.reduced (h : Side e P)
    (ha : Light.Deep 5 (e*5) (subst (x K) (y K+along f) (turn (↑(e*5:ℕ)) P))) :
    Bound ordinary (out (Jet.ofPoly f) e P) e := by
  have hx : Bound (dir 2 1) (x K) (dir 2 11 0) := bound_x _ _
  have hq := curve_bound (Jet.ofPoly f)
  have hs := h.cap.reindex_subst hx hq (i := 1) (by
    rw [show x K = MvPolynomial.monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_dir])
  rw [dir_one,lift_curve] at hs
  unfold out project
  rw [← hs]
  intro d hd
  obtain ⟨m,hm,rfl⟩ := reindex_hit hd
  have hu := x_order_le (Jet.deep ha) hm
  have hv := h.cap.subst hx hq _ hm
  rw [wt_dir] at hv
  rw [wt_ordinary,degree_pair,idx_left,idx_right,wt_dir]
  omega

theorem Input.source (h : Input P Q f J) (t : Jet K) :
    localJac 9 16 (out t 9 P) (out t 16 Q) = C (-2*J)*move t^2 := by
  have hp : Bound (inward (-11) (-2)) (turn 45 P) 99 := h.left.cap
  have hq : Bound (inward (-11) (-2)) (turn 80 Q) 176 := h.right.cap
  have he := reindex_inward hp hq 45 80
  rw [h.eqn,show ((-2:ℤ):Plane K)*(C J*(x K^121*y K^2)) = C (-2*J)*(x K^121*y K^2) by
    rw [map_mul,map_neg,map_ofNat]; push_cast; ring,reindex_xy] at he
  unfold out project
  rw [localJac_subst_y]
  change subst (x K) (move t) (localJac ((-2:ℤ)*45+99) ((-2:ℤ)*80+176)
    (reindex (inward (-11) (-2)) 99 1 (turn 45 P))
    (reindex (inward (-11) (-2)) 176 1 (turn 80 Q))) * _ = _
  rw [he,show pderiv 1 (move t) = 1 by simp [move,x,y]]
  simp only [map_mul,map_pow,subst_C,subst_x,subst_y,mul_one]
  change C (-2)*C J*(x K^0*(move t)^2) = _
  rw [pow_zero,one_mul]

end J2.NineSixteen

module

public import J2.TwoTwentyFour.Fourth.Jet
public import J2.TwoTwentyFour.Fourth.Simple

/-! # Combining both terminal bounds on the same polynomial -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Fourth
open MvPolynomial Cover TwoRoots Residue

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {a b c d t w l J : K}

def back (a b c d : K) (e : ℕ) (P : Plane K) :=
  reindex (dir 1 0) (↑(2*e:ℕ)) 1 (moved a b c d e P)

def slope (w l : K) := y K+C (w^4)*x K+C (offset w l)

theorem drift_bound (a b c d : K) : Bound (inward 2 3) (drift a b c d) (-2) := by
  have hx (n : ℕ) (hn : 0 < n) (z : K) : Bound (inward 2 3) (C z*x K^n) (-2) :=
    (((bound_x _ _).pow n).C_mul z).mono (by simp; omega)
  exact ((((bound_y _ _).add (hx 4 (by decide) _)).sub (hx 3 (by decide) _)).sub
    (hx 2 (by decide) _)).sub (by simpa using hx 1 (by decide) (d*a+b*c))

theorem drift_move (a b c d : K) : ∃ G : Polynomial K, drift a b c d = moveY G := by
  refine ⟨-Polynomial.C a⁻¹*Polynomial.X^4+Polynomial.C (a⁻¹*b)*Polynomial.X^3+
    Polynomial.C c*Polynomial.X^2+Polynomial.C (d*a+b*c)*Polynomial.X,?_⟩
  simp only [drift,moveY,map_add,map_neg,map_mul,map_pow,along_C,along_X]
  ring

namespace Side
variable (h : Side P e a b c d w l) (ha : a ≠ 0)
include h ha

theorem edge_back : entry (back a b c d e P) 0 (2*e) ≠ 0 := by
  obtain ⟨G,hg⟩ := drift_move a b c d
  rw [back,(h.upper ha).reindex_entry (i := 2*e) (by omega),moved,hg,← slice_coeff,
    h.horizontal.slice_moveY,slice_coeff]
  exact h.edge

theorem low_back : Bound (dir 3 (-2)) (back a b c d e P) e := by
  have hb : Bound (inward 2 3) (moved a b c d e P) (-(↑(5*e:ℕ):ℤ)) :=
    h.deep.subst (bound_x _ _) (drift_bound _ _ _ _)
  intro m hm
  have hh := (h.upper ha).reverse_slope hb m hm
  rw [wt_dir] at hh ⊢
  omega

abbrev tailY (a b c d : K) := y K+C a⁻¹*x K^7-C (a⁻¹*b)*x K^5-C c*x K^3-C (d*a+b*c)*x K

theorem high_back [CharZero K] (hw : w ≠ 0) :
    Bound (dir 2 (-1)) (subst (x K) (slope w l) (back a b c d e P)) e := by
  obtain ⟨S,hS⟩ : ∃ S : Plane K, subst (x K^2) (x K^3*tailY a b c d)
      (subst (x K) (cut w l) (inner e P)) = x K^(3*e)*S := by
    have he := congrArg (subst (x K) (tailY a b c d))
      (zoom_eq (a := 3) (b := 2) (h.simple_bound hw))
    rw [zoom,subst_subst,map_pow,subst_x,map_mul,map_pow,subst_x,subst_y,map_mul,map_pow,subst_x] at he
    exact ⟨_,he⟩
  have hx := sx_ne K
  have hs := congrArg (embed K) hS
  rw [subst_subst,subst_x,map_subst,map_pow,map_mul,map_pow] at hs
  refine probe_bound (by decide) (one_ne_zero : (1:K) ≠ 0) one_ne_zero
    (U := 1) (V := y K) (by simp) (by simp) (T := S) ?_
  rw [readAt,dir_zero,dir_one,neg_neg,zpow_one,map_one,mul_one,
    show (2:ℤ) = ↑(2:ℕ) from rfl,zpow_neg,zpow_natCast,at_subst,at_x,
    back,at_reindex (h.upper ha) _ (inv_ne_zero (pow_ne_zero 2 hx)),dir_zero,dir_one,
    zpow_neg_one,inv_inv,neg_zero,zpow_zero,one_mul,moved,at_subst,at_x,← h.link,
    at_subst,at_x,map_mul,at_x,at_y]
  have hy : embed K (x K)^2 * atPair (base K) (embed K (x K)^2)
      (atPair (base K) (embed K (x K)^2)⁻¹ (embed K (x K)*embed K (y K)) (slope w l))
      (drift a b c d) = embed K (subst (x K^2) (x K^3*tailY a b c d) (cut w l)) := by
    simp only [base,RingHom.comp_apply,cut,tailY,slope,drift,map_add,map_sub,map_mul,map_pow,
      subst_x,subst_y,subst_C,at_C,at_x,at_y]
    field_simp
    simp only [one_div]
    ring
  rw [hy,show base K = (embed K).comp C from rfl,hs,← mul_assoc,← zpow_natCast _ 2,← zpow_neg,
    ← zpow_mul,← zpow_natCast _ (3*e),← zpow_add₀ hx]
  congr 2
  omega

end Side

end J2.TwoTwentyFour.Fourth

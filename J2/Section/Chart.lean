module

public import J2.Section.Value
public import J2.Local.Chart
public import J2.Horizontal

/-! # Local values of rational sections in finite crossing coordinates -/

@[expose] public section
noncomputable section
namespace J2.Section
open Polynomial TwoRoots

variable {K : Type*} [Field K] {P Q : Plane K} {A B D H R : Polynomial K}
    {f g : RatPlane K} {a b t : K}
    {z : K} {p e n : ℕ}

theorem at_border (P : Plane K) (a : K) :
    atPair (RingHom.id K) 0 a P = (border P).eval a := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [at_C,border_C,eval_C]; rfl
  | add p q hp hq => rw [map_add,map_add,eval_add,hp,hq]
  | mul_X p i ih =>
    rw [map_mul,map_mul,eval_mul,ih]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [← show x K = MvPolynomial.X 0 from rfl,at_x,border_x,eval_zero]
    rw [← show y K = MvPolynomial.X 1 from rfl,at_y,border_y,eval_X]

theorem match_at (hd : D = (X-C t)^p*H) (hh : H.eval t ≠ 0)
    (hr : R.eval t = z*H.eval t) :
    ∃ (w : RatPlane K) (b : K), LocalValue t w b ∧
      poly K (X-C t)^p*(poly K R/poly K D) = poly K (X-C t)*w+base K z := by
  have hv : H ≠ 0 := by intro he; exact hh (by simp [he])
  have hU : (R-C z*H).IsRoot t := by rw [IsRoot,eval_sub,eval_mul,eval_C,hr,sub_self]
  obtain ⟨U,hu⟩ := dvd_iff_isRoot.mpr hU
  refine ⟨poly K U/poly K H,U.eval t/H.eval t,
    ⟨U,H,hh,(mul_div_cancel₀ _ (nz hv)).symm,(mul_div_cancel₀ _ hh).symm⟩,?_⟩
  have hx := nz (X_sub_C_ne_zero t)
  have hH := nz hv
  have he := congrArg (poly K) hu
  rw [map_sub,map_mul,poly_C,map_mul] at he
  rw [hd,map_mul,map_pow]
  field_simp
  linear_combination he

theorem at_translate (t : K) (f : RatPlane K) (P : Plane K) :
    atPair (base K) (poly K (X-C t)) f (translateX t P) = graph f P := by
  rw [translateX,at_subst,map_add,at_x,at_C,at_y,map_sub,poly_C,sub_add_cancel]
  rfl

/-- Evaluate a finite crossing on a section with the correct constant term
in the mixed chart. The value is read off on the ordinary tangent line. -/
theorem local_eval (h : Bound (mixed p 1) (translateX t P) e)
    (hd : Bound (inward 1 1) (centerFace (mixed p 1) e 1 z (translateX t P)) (-(n:ℤ)))
    (hn : n ≤ e) (hw : LocalValue t g b)
    (hr : poly K (X-C t)^p*f = poly K (X-C t)*g + base K z) :
    LocalValue t (poly K (X-C t)^(e-n)*graph f P)
      ((border (reindex (inward 1 1) (-(n:ℤ)) 1
        (centerFace (mixed p 1) e 1 z (translateX t P)))).eval b) := by
  have hx := nz (X_sub_C_ne_zero t)
  have ht : LocalValue t (poly K (X-C t)) 0 := by
    have hl := LocalValue.of_poly t (X-C t)
    rw [eval_sub,eval_X,eval_C,sub_self] at hl
    exact hl
  have hv := ht.pair hw (reindex (inward 1 1) (-(n:ℤ)) 1
    (centerFace (mixed p 1) e 1 z (translateX t P)))
  rw [at_border,at_reindex hd _ hx,inward_zero,inward_one,neg_neg,zpow_one,zpow_neg,
    zpow_natCast,centerFace,at_subst,at_x,map_add,at_y,at_C,← hr,at_reindex h _ hx,
    mixed_zero,mixed_one,neg_neg,zpow_one,zpow_natCast,zpow_neg,zpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero p hx),at_translate,← mul_assoc,mul_comm _ (_^e),
    ← pow_sub₀ _ hx hn] at hv
  exact hv

/-- The first output is regular along any section with this constant term,
and the second has a simple pole with a nonzero leading coefficient. -/
structure Contact (p e n : ℕ) (z : K) (P Q : Plane K) : Prop where
  left : Bound (mixed p 1) P e
  right : Bound (mixed p 1) Q (↑(n+1:ℕ))
  regular : Bound (inward 1 1) (centerFace (mixed p 1) e 1 z P) (-(e:ℤ))
  pole : Bound (inward 1 1) (centerFace (mixed p 1) (↑(n+1:ℕ)) 1 z Q) (-(n:ℤ))
  lead : ∀ b : K, (border (reindex (inward 1 1) (-(n:ℤ)) 1
    (centerFace (mixed p 1) (↑(n+1:ℕ)) 1 z Q))).eval b ≠ 0

def Values (t : K) (f : RatPlane K) (P Q : Plane K) : Prop :=
  (∃ a, LocalValue t (graph f P) a) ∧
  ∃ b, b ≠ 0 ∧ LocalValue t (poly K (X-C t)*graph f Q) b

theorem Contact.values (h : Contact p e n z (translateX t P) (translateX t Q))
    (hd : D = (X-C t)^p*H) (hh : H.eval t ≠ 0) (hr : R.eval t = z*H.eval t) :
    Values t (poly K R/poly K D) P Q := by
  obtain ⟨w,b,hw,he⟩ := match_at hd hh hr
  have h₀ := local_eval h.left h.regular le_rfl hw he
  have h₁ := local_eval h.right h.pole (by omega) hw he
  rw [Nat.sub_self,pow_zero,one_mul] at h₀
  rw [Nat.add_sub_cancel_left,pow_one] at h₁
  exact ⟨⟨_,h₀⟩,_,h.lead b,h₁⟩

end J2.Section

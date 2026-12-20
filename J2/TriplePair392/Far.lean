module

public import J2.TriplePair392.Lift

/-! # A common center on the reciprocal side -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open TwoRoots Cover Twisted Sixfold.Last Sixfold.Last.Test

variable {L : Plane K}

private theorem shifted_probe {w : Weight} {n : ℤ} (z : K) (hw : w 0 ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : border (center z U) = Polynomial.C a) (hv : border (center z V) = Polynomial.C b*Polynomial.X)
    (he : readAt w P U V = embed K (x K)^(-n)*embed K T) : Bound w P n := by
  by_cases hz : P = 0
  · rw [hz]; exact bound_zero _ _
  obtain ⟨d,ht⟩ := top_exists w hz
  apply ht.bound.mono
  by_contra! hn
  obtain ⟨m,hm,hd⟩ := ht.realized
  have hc := probe_coeff ht.bound hw hu hv
    (show wt w (idx (m 0) (m 1)) = d by rw [idx_eta,hd])
  have hs : center z (probe w d P U V) = probe w d P (center z U) (center z V) := by
    simp only [center,probe,map_sum,map_mul,map_pow,subst_x,subst_C]
  rw [← hs,probe_clear ht.bound hn.le he,center,map_mul,map_pow,subst_x,map_mul,map_pow,
    border_x,zero_pow
    (by omega : (d-n).toNat ≠ 0),zero_mul,Polynomial.coeff_zero,entry,idx_eta] at hc
  exact mul_ne_zero (mul_ne_zero (mem_support_iff.mp hm) (pow_ne_zero _ ha))
    (pow_ne_zero _ hb) hc.symm

def shift (t c d b : K) : Polynomial K :=
  Polynomial.C t*quad K -
    (Polynomial.C (b*c)*Polynomial.X + Polynomial.C (b^2*d))

def read (L U : Plane K) (t b : K) :=
  atPair (base K) (axisZ L t) (base K b * axisT U)

private theorem height (L U : Plane K) (t b : K) :
    read L U t b (vertical (quad K)) =
      (embed K (x K)^4)⁻¹ * embed K (C (b^2)*U^2-x K^4) := by
  have hx := sx_ne K
  simp only [read,quad,map_sub,map_one,map_pow,vertical_X,at_y,map_mul,
    axisT,base,RingHom.comp_apply]
  field_simp

private theorem width (h : Test 0 a t u c d z U V L) (b : K) :
    read L U t b (coord (shift t c (tail a t u c d) b)) =
      embed K (x K)^2 * embed K (C (b^2)*V - L) := by
  have hw := congrArg (embed K) h.width
  simp only [map_mul,map_pow,map_sub,pow_zero,one_mul] at hw
  have hx := sx_ne K
  simp only [read,coord,shift,quad,map_add,map_sub,map_one,map_pow,map_mul,vertical_X,
    vertical_C,at_x,at_y,at_C,axisZ,axisT,base,RingHom.comp_apply]
  field_simp
  linear_combination -(embed K (C b))^2 * (embed K (x K))^2 * hw

private theorem read_swap (h : Test 0 a t u c d z U V L) (b : K) (P : Plane K) :
    readAt (dir 2 (-2)) (subst (y K) (x K) P) (C b*U) (C (b^2)*V - L) =
      read L U t b (subst (coord (shift t c (tail a t u c d) b)) (y K) P) := by
  rw [readAt,dir_zero,dir_one,neg_neg,show (2:ℤ) = ↑(2:ℕ) by rfl,
    zpow_neg,zpow_natCast,at_subst,at_y,at_x]
  have hb : (embed K (x K)^2)⁻¹ * embed K (C b*U) = base K b * axisT U := by
    rw [map_mul,axisT,base,RingHom.comp_apply]
    ring
  rw [hb,read,at_subst,at_y,← width h b]
  rfl

theorem cap (h : Test 0 a t u c d z U V L) (hp : Side P e a c d) (hb : b ≠ 0)
    (hd : Raw (dilate 1 b 1 (out a t u e P)) e) :
    Bound (dir (-1) 1) (raise (e*2) (shift t c (tail a t u c d) b⁻¹)
      (dilate 1 b 1 (out a t u e P))) (↑(e*4:ℕ)) := by
  obtain ⟨S,hS⟩ := h.out_eval hp.cover hp.reg
  change atPair (base K) (axisZ L t) (axisT U) (out a t u e P) = embed K S at hS
  have hr : read L U t b⁻¹ (dilate 1 b 1 (out a t u e P)) = embed K S := by
    rw [read,dilate,map_one,one_mul,one_mul,at_subst,at_x,map_mul,at_C,at_y,
      ← mul_assoc,← map_mul,mul_inv_cancel₀ hb,map_one,one_mul,hS]
  let A := raise (e*2) (shift t c (tail a t u c d) b⁻¹) (dilate 1 b 1 (out a t u e P))
  have hw : readAt (dir 2 (-2)) (subst (y K) (x K) A) (C b⁻¹*U) (C (b⁻¹^2)*V - L) =
      embed K (x K)^(-(↑(e*8:ℕ):ℤ))*embed K ((C (b⁻¹^2)*U^2-x K^4)^(e*2)*S) := by
    unfold A
    rw [read_swap h,raise_subst _ hd.bound,map_mul,map_pow,height,hr,map_mul,map_pow,
      zpow_neg,zpow_natCast,mul_pow,inv_pow,← pow_mul,show 4*(e*2) = e*8 by omega,mul_assoc,map_pow (embed K)]
  have h₁ : border (center (b^2*c) (C b⁻¹*U)) = Polynomial.C b⁻¹ := by
    simp [border_center,h.unit]
  have h₂ : border (center (b^2*c) (C (b⁻¹^2)*V - L)) =
      Polynomial.C (b⁻¹^2)*Polynomial.X := by
    simp [border_center,h.next,h.linear]
    have he : Polynomial.C (b⁻¹^2) * Polynomial.C b ^ 2 = 1 := by
      rw [← map_pow,← map_mul,← mul_pow,inv_mul_cancel₀ hb,one_pow,map_one]
    rw [inv_pow] at he
    linear_combination Polynomial.C c * he
  have ht := shifted_probe _ (by decide : dir 2 (-2) 0 ≠ 0)
    (inv_ne_zero hb) (pow_ne_zero _ (inv_ne_zero hb)) h₁ h₂ hw
  have hs := ht.subst (show Bound (dir (-2) 2) (y K) (dir 2 (-2) 0) from bound_y _ _)
    (show Bound (dir (-2) 2) (x K) (dir 2 (-2) 1) from bound_x _ _)
  rw [subst_subst,subst_y,subst_x,subst_id] at hs
  intro m hm
  have := hs m hm
  rw [wt_dir] at this ⊢
  omega

end J2.TriplePair392

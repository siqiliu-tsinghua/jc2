module

public import J2.Sixfold392.Fork

/-! # The sharper bound at the fixed point of the split -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

open TwoRoots Cover Sixfold.Last

def Strong (P : Plane K) (e : ℕ) := Bound (inward 17 6) P (-(↑(83*e:ℕ):ℤ))

theorem stronger (h : Bound (inward (↑(11:ℕ)) (↑(5:ℕ))) P (-((↑(11:ℕ):ℤ)*(e*6:ℕ))))
    (hs : Starts (child 11 5 e 0 P) (e*1))
    (ht : Bound (inward (↑(19:ℕ)) (↑(6:ℕ))) (child 11 5 e 0 P) (-((↑(19:ℕ):ℤ)*(e*1:ℕ)))) :
    Third P e ∧ Strong P e := by
  have he : zoom 11 5 P = x K^(11*(e*6))*child 11 5 e 0 P := by
    rw [← Nat.cast_mul] at h
    rw [zoom_eq h]
    simp [child,centerFace]
  have hb := combine he ht (by decide) (by decide)
  refine ⟨⟨?_,by rw [show 66*e = 11*(e*6) by omega,Nat.cast_mul]; exact h,?_⟩,?_⟩
  · intro d hd
    have hh := hb _ hd
    have hh' := h _ hd
    rw [wt_inward] at hh hh' ⊢
    omega
  · rw [show 66*e = 11*(e*6) by omega,Nat.cast_mul]
    simpa [child,centerFace] using hs
  · intro d hd
    have hh := hb _ hd
    rw [wt_inward] at hh ⊢
    omega

variable [CharZero K]

structure Window (P : Plane K) (e : ℕ) : Prop extends Double P e where
  deep : Bound (dir 6 (-5)) P e

theorem window (h : Side P e a c d) (ha : a ≠ 0) (he : 0 < e)
    (ht : Third (near a t u P) e ∧ Strong (near a t u P) e) :
    Window (out a t u e P) e := by
  have hw : Bound (inward (↑(17:ℕ)) (↑(6:ℕ))) (near a t u P) (-(↑(83*e:ℕ):ℤ)) := ht.2
  exact ⟨h.third ha he ht.1, (h.read ha (by decide : 5 < 6*2)
    (n := e) (m := 83*e) (by omega) (zoom_eq hw)).bound⟩

omit [CharZero K] in
theorem Window.lower (h : Window P e) (t c d : K) :
    Bound (inward 19 5) (subst (x K) (y K-C d*x K^3) (moved t c d e P)) (-(↑(e*19:ℕ):ℤ)) := by
  have hb : Bound (inward 19 5) (flip e P) (-(↑(e*19:ℕ):ℤ)) := by
    intro m hm
    obtain ⟨l,hl,rfl⟩ := reindex_hit hm
    have hh := h.deep _ hl
    rw [wt_dir] at hh
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (Last.high h.toDouble _ hl)),
      Last.w,wt_mixed]
    omega
  rw [moved,subst_subst]
  simp only [drift,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C]
  rw [show y K-C d*x K^3-C t*x K^5+C c*x K^4+C d*x K^3 =
      y K-C t*x K^5+C c*x K^4 by ring]
  apply hb.subst (bound_x _ _)
  exact ((bound_y _ _).sub ((((bound_x _ _).pow 5).C_mul _).mono (by decide))).add
    ((((bound_x _ _).pow 4).C_mul _).mono (by decide))


end J2.Sixfold392

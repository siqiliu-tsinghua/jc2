module

public import J2.OneTwentySix.Boundary

/-! # Eliminating the free multiple of the first polynomial -/

@[expose] public section
noncomputable section
namespace J2.OneTwentySix
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {i j e : ℕ}

theorem Region.vanish (h : Region e P) (he : 14*e < i+2*j ∨ 2*e+2*j < 3*i) :
    entry P i j = 0 := by
  by_contra hn
  have hu := h.upper _ (mem_support_iff.mpr hn)
  have hl := h.lower _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at hu hl
  omega

variable [CharZero K]

structure Fixed (P Q : Plane K) : Prop extends Frame P Q (1/12) (2/27) where
  p₁ : entry P 4 4 = 5/4
  p₂ : entry P 6 7 = 1/2
  q₁ : entry Q 4 3 = 5
  q₂ : entry Q 6 6 = 16/3
  q₃ : entry Q 8 9 = 8/3
  q₄ : entry Q 10 12 = 2/3
  q₅ : entry Q 8 10 = 0

theorem trim [IsAlgClosed K] {z J : K} (hp : Band 2 P z) (hq : Band 3 Q z)
    (hz : z ≠ 0) (hJ : J ≠ 0) (hj : jac P Q = C J*x K^3) :
    ∃ U V : Plane K, Fixed U V := by
  obtain ⟨U,V,w,e₁,e₂,f₁,f₂,f₃,f₄⟩ := normalized hp hq hz hJ hj
  let a := 12*entry V 8 10
  let W := V-C a*U
  have eq (i j : ℕ) (he : 28 < i+2*j ∨ 4+2*j < 3*i) :
      entry W i j = entry V i j := by
    rw [show W = _ from rfl,entry_sub,entry_scale,w.fst.toRegion.vanish he,mul_zero,sub_zero]
  have hs : Sheet 3 W 1 (2/27) := by
    refine ⟨⟨w.snd.upper.sub ((w.fst.upper.mono (by decide)).C_mul a),
      w.snd.lower.sub ((w.fst.lower.mono (by decide)).C_mul a)⟩,w.snd.pn,?_⟩
    intro i j h
    rw [eq i j (by omega),w.snd.edge i j h]
  have hc : entry U 8 10 = 1/12 := w.fst.corner
  refine ⟨U,W,⟨w.fst,hs,w.p₀,?_,?_⟩,e₁,e₂,?_,?_,?_,?_,?_⟩
  · rw [eq _ _ (by decide),w.q₀]
  · rw [show W = _ from rfl,jac_sub_right,jac_C_mul_right,jac_self,mul_zero,sub_zero,w.jacobian]
  · rw [eq _ _ (by decide),f₁]
  · rw [eq _ _ (by decide),f₂]
  · rw [eq _ _ (by decide),f₃]
  · rw [eq _ _ (by decide),f₄]
  · rw [show W = _ from rfl,entry_sub,entry_scale,hc]
    unfold a
    ring

end J2.OneTwentySix

module

public import J2.Direct.Inside

/-! # Clearing the last powers of X in the direct triple family -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Direct

variable {K : Type*} [Field K] {P Q W : Plane K} {J : K} {m n r s k : ℕ} {E F : ℤ}

theorem reindex_source (W : Plane K) (J : K) (n : ℕ) :
    reindex (inward 4 1) (1-n) 1 (C J*(x K^n*(y K+W))) =
    x K*(C J*(x K^4*y K+subst (x K) (x K^4*y K) W)) := by
  have hx : Bound (inward 4 1) (x K^n) (1-n) :=
    ((bound_x K _).pow n).mono (by rw [inward_zero]; omega)
  have hv : Bound (inward 4 1) (y K+W) 0 := by
    intro d _; rw [wt_inward,one_mul]; omega
  have hh : reindex (inward 4 1) (1-n) 1 (x K^n) = x K := by
    simpa using reindex_xy (inward 4 1) (1-n) n 0 (1:K)
  rw [reindex_C_mul,show (1-n:ℤ) = 1-n+0 by ring,hx.reindex_mul hv,hh,
    show reindex (inward 4 1) 0 1 (y K+W) = _ from reindex_unscaled 4 (y K+W),map_add,subst_y]
  ring

theorem jac_unpad [CharZero K] (hp : Bound (inward 4 1) P (-E))
    (hq : Bound (inward 4 1) Q (-F)) (ho : Offset W 3)
    (he : localJac E F P Q = C J * (x K^n * (y K+W))) (hn : E+F = n+3) :
    jac (reindex (inward 4 1) (-F) 1 Q) (reindex (inward 4 1) (-E) 1 P) =
      C J*(x K^4*y K+W) := by
  have ht := reindex_inward hp hq E F
  rw [one_mul,one_mul,add_neg_cancel,add_neg_cancel,Int.cast_one,one_mul,he,
    show -E+-F+4 = 1-n by omega,reindex_source,subst_of_pderiv_one_zero ho.partial] at ht
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  rw [← ht,jac,localJac,radial,radial,Int.cast_zero]
  ring

theorem compressed_bound (hp : Level (high k) P m)
    (hb : Level (inward 4 1) P m) :
    Bound (dir k 1) (reindex (inward 4 1) (m* -4) 1 P) m := by
  intro d hd
  obtain ⟨t,ht,rfl⟩ := reindex_hit hd
  have h₁ := hp t ht
  have h₂ := hb t ht
  rw [high,wt_dir,dir_one] at h₁
  rw [inward_one] at h₂
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr h₂),wt_inward]
  push_cast at h₁
  linear_combination h₁

theorem Frame.offset_ne (h : Frame k r s P Q J)
    (hp : Level (inward 4 1) (slide W P) r) : W.coeff (idx 0 0) ≠ 0 := by
  have hh : (border (slide W P)).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,border_coeff]
    by_contra hn
    have ht := hp _ (mem_support_iff.mpr hn)
    norm_num [wt_inward] at ht
    have := h.family.left
    omega
  intro hz
  rw [← border_coeff,Polynomial.coeff_zero_eq_eval_zero] at hz
  rw [slide,border_subst,Polynomial.eval_comp,map_add,border_y,Polynomial.eval_add,
    Polynomial.eval_X,hz,zero_add] at hh
  exact h.left hh

/-- The degree-three component comes first so the leading bracket is positive. -/
structure Small (k : ℕ) (P Q W : Plane K) (J μ : K) : Prop where
  kp : 0 < k
  jn : J ≠ 0
  offset : Offset W 3
  constant : W.coeff (idx 0 0) ≠ 0
  lead : face (dir 1 3) 3 W = C μ*x K^3
  source : jac P Q = C J * (x K^4*y K+W)
  dp : Bound (dir k 1) P (↑(3*k+1:ℕ))
  dq : Bound (dir k 1) Q (↑(2*k+1:ℕ))
  p : Triple.Cap P 3 μ
  q : Triple.Cap Q 2 μ
  corner : idx 0 (2*k+1) ∈ Q.support

theorem Frame.small [CharZero K] [IsAlgClosed K] (h : Frame k r s P Q J) :
    ∃ U V W : Plane K, ∃ μ : K, Small k U V W J μ := by
  obtain ⟨W,ho,hp⟩ := h.peel (by decide : 4 ≤ 4)
  obtain ⟨μ,hw⟩ := ho.lead
  have hq := h.fourth ho hp
  have he : localJac (↑(r*4:ℕ)) (↑(s*4:ℕ)) (slide W P) (slide W Q) =
      C J * (x K^((r+s)*4-3) * (y K+W)) := by
    rw [ho.source,h.source,slide,map_mul,map_mul,map_pow,subst_x,subst_y,subst_C]
  have hr := h.family.left
  have hs := h.family.right
  have h₁ := compressed_bound (offset_high h.highQ ho) hq
  have h₂ := compressed_bound (offset_high h.highP ho) hp
  have h₃ := Triple.compressed_corner (h.corner ho).1 hp
  have hn := h.offset_ne hp
  have h₄ : (r:ℤ)* -4 = -↑(r*4:ℕ) := by omega
  have h₅ : (s:ℤ)* -4 = -↑(s*4:ℕ) := by omega
  rw [h₅] at h₁
  rw [h₄] at h₂ h₃
  norm_num only [Nat.cast_ofNat] at hp hw
  rw [Level,inward_one,h₄] at hp
  rw [Level,inward_one,h₅] at hq
  have hi := jac_unpad hp hq ho he (by omega)
  refine ⟨_,_,W,μ,h.family.pos,h.jn,ho,hn,hw,hi,?_,?_,?_,?_,?_⟩
  · rw [← hs]; exact h₁
  · rw [← hr]; exact h₂
  · exact h.q.cap ho hw hq (by decide) (by omega)
  · exact h.p.cap ho hw hp (by decide) (by omega)
  · rw [← hr]; exact h₃

theorem small [CharZero K] [IsAlgClosed K] {H : Plane K} {z : K} (u : Family k r s)
    (h : Branch P Q H z 16 r s 12 4 4 1 4 3 3) :
    ∃ U V W : Plane K, ∃ J μ : K, Small k U V W J μ := by
  obtain ⟨_,_,_,_,_,_,hh,hb⟩ := input u h
  obtain ⟨_,_,h',hp,hq⟩ := hh.lower (l := 5) (by decide) hb
  obtain ⟨U,V,W,μ,h₀⟩ := (h'.frame hp hq).small
  exact ⟨U,V,W,_,μ,h₀⟩

end J2.Direct

module

public import J2.FourClusters.Forms

/-! # Matching two successive coefficients on an outer branch -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K}
  {J u v w a b c d e l r s t z : K} {f g : K[X]} {i j n m : ℕ}

open GD (Agree)

variable {G : Quart K} {A B : Cubic K}

theorem outer_linear (hf : f.eval 0 ≠ 0)
    (h : X^3 ∣ C a*X*f^2+C b*X^2*f) : a = 0 ∧ b = 0 := by
  have ht : X^2 ∣ C a*f+C b*X := by
    rw [show C a*X*f^2+C b*X^2*f = f*(X*(C a*f+C b*X)) by ring,
      GD.xpow_cancel hf,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at h
    exact h
  have he := X_pow_dvd_iff.mp ht 0 (by decide)
  rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,eval_C,eval_X,mul_zero,add_zero] at he
  obtain rfl := (mul_eq_zero.mp he).resolve_right hf
  have hb := X_pow_dvd_iff.mp ht 1 (by decide)
  simpa [coeff_C_mul] using hb

theorem outer_compare (hf : f.eval 0 ≠ 0) (hr : X^7 ∣ atCurve f (G.raw l))
    (hp : Agree 3 (C (B.outer l)*atCurve f A.raw) (C (A.outer l)*atCurve f B.raw)) :
    B.outer l*A.b-A.outer l*B.b = (B.outer l*A.a-A.outer l*B.a)*G.g₃ ∧
    B.outer l*A.c-A.outer l*B.c = (B.outer l*A.a-A.outer l*B.a)*G.g₂ := by
  rw [← sub_eq_zero,← sub_eq_zero (a := B.outer l*A.c-A.outer l*B.c)]
  apply outer_linear hf
  let t := B.outer l*A.a-A.outer l*B.a
  have he : X^3 ∣ f^3+C G.g₃*X*f^2+C G.g₂*X^2*f+C l := by
    apply (GD.xpow_cancel hf).mp
    have hv := (pow_dvd_pow X (by decide : 3 ≤ 7)).trans hr
    rw [Quart.read] at hv
    convert dvd_sub hv (dvd_mul_right (X^3) (C G.g₁*f+C G.g₀*X)) using 1
    ring
  have h₀ : B.outer l*A.t-A.outer l*B.t = t*l := by unfold t Cubic.outer; ring
  have ht := congrArg C h₀
  unfold Agree at hp
  rw [Cubic.read,Cubic.read] at hp
  have hd := dvd_sub (dvd_sub hp (dvd_mul_of_dvd_right he (C t)))
    (dvd_mul_right (X^3) (C (B.outer l)*C A.d-C (A.outer l)*C B.d))
  convert hd using 1
  simp only [t,map_sub,map_mul] at ht ⊢
  linear_combination -ht

structure Aligned (G : Quart K) (A B : Cubic K) (l J : K) : Prop where
  pair : Pair J l B.t (B.outer l) A.t (A.outer l)
  first : B.outer l*A.b-A.outer l*B.b = (B.outer l*A.a-A.outer l*B.a)*G.g₃
  second : B.outer l*A.c-A.outer l*B.c = (B.outer l*A.a-A.outer l*B.a)*G.g₂
  source : Identity (G.plane l) A.plane B.plane J

theorem Frame.aligned (h : Frame U V W f l J) :
    ∃ G A B, Aligned G A B l J := by
  obtain ⟨G,rfl⟩ := quart_form h
  obtain ⟨A,rfl⟩ := cubic_form h.second
  obtain ⟨B,rfl⟩ := cubic_form h.third
  have ht := h.pair
  have hs := h.source
  have hp := h.parallel
  rw [B.inside,A.inside,B.outside h.axis,A.outside h.axis] at ht
  rw [Quart.physical,Cubic.physical,Cubic.physical] at hs
  rw [B.outside h.axis,A.outside h.axis] at hp
  have hf : f.eval 0 ≠ 0 := fun he => ht.ln (by have := h.axis; simpa [he] using this.symm)
  have hb := outer_compare hf h.root hp
  exact ⟨G,A,B,ht,hb.1,hb.2,hs⟩

end J2.FourClusters

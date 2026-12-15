module

public import J2.Sixteen.Lift
public import J2.Approx.Window

/-! # The missing term of the fourth root imposes a linear relation on the child -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

open Fold

omit [IsAlgClosed K] in
private theorem first_gap {F S : Series K} (hs : S 0 0 ≠ 0)
    (hz : S 0 1 = 0) (hv : F 0 1 = 0) (hg : S 2 1 = 0)
    (ht : ∀ k m, 6*k < precision 2+m → Fold.row S F (coeffs (logWeight 8 2)) k m = 0) :
    4*F 0 0*F 2 1 = 3*F 1 0*F 1 1 := by
  have h₁ := ht 1 0 (by decide)
  have h₂ := ht 1 1 (by decide)
  have h₃ := ht 2 1 (by decide)
  norm_num [Fold.row,Fold.coeffs,logWeight,Finset.sum_range_succ,hz,hv,hg] at h₁ h₂ h₃
  apply mul_left_cancel₀ hs
  linear_combination 3/4*F 1 1*h₁ + 3/4*F 1 0*h₂ - F 0 0*h₃

theorem Fifth.first_gap (h : Fifth P Q R H f L J b) (hr : Reverse P) :
    4*entry P 0 32*entry P 11 23 = 3*entry P 6 27*entry P 5 28 := by
  obtain ⟨S,hs,hl,hb,hd⟩ := h.lift hr.1 (by decide) (by decide : 0 < 2)
  have hg := h.gap (i := 11) (j := 3) (u := 11) hr (by decide) (by decide)
    hs hl hd (by decide) (by decide) (by decide) rfl
  have hn : read 12 S 0 0 ≠ 0 := by
    rw [(show At 12 0 0 0 12 by constructor <;> decide).read_eq,
      entry,← border_coeff,hs,show 12 = 0+12 by rfl,coeff_X_pow_mul,coeff_zero_eq_eval_zero]
    simp [h.other]
  have hv : border P ≠ 0 := h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)
  exact Sixteen.first_gap (F := read 32 P) hn rfl rfl hg
    (fun _ _ hm => log_zero (s := 8) (n := 2) hb h.tie.first hv hd hm)

def Gap (U : Plane K) : Prop :=
  4*(border U).coeff 32*(coeffX U 1).coeff 23 =
    3*(border U).coeff 27*(coeffX U 1).coeff 28

theorem Fifth.child_gap (h : Fifth P Q R H f L J b) (hr : Reverse P) (u : K) :
    Gap (MvPolynomial.C u*focus 6 5 32 P) := by
  have h₁ := h.tie.first.focus_read (by decide) (i := 0) (j := 32) (q := 0) rfl
  have h₂ := h.tie.first.focus_read (by decide) (i := 1) (j := 23) (q := 11) rfl
  have h₃ := h.tie.first.focus_read (by decide) (i := 0) (j := 27) (q := 6) rfl
  have h₄ := h.tie.first.focus_read (by decide) (i := 1) (j := 28) (q := 5) rfl
  unfold Gap
  rw [border_coeff,border_coeff,coeffX_coeff,coeffX_coeff]
  change 4*entry _ 0 32*entry _ 1 23 = 3*entry _ 0 27*entry _ 1 28
  rw [entry_scale,entry_scale,entry_scale,entry_scale,h₁,h₂,h₃,h₄]
  linear_combination u^2*h.first_gap hr

end J2.Sixteen

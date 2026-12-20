module

public import J2.NineSixteen.Axis

/-! # Parity, leading entries and the low orders on the original axis -/

@[expose] public section
noncomputable section
namespace J2.NineSixteen
open MvPolynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R S T : Plane K} {a b c d z J v w u β : K}
    {f g L F D A : Polynomial K} {i j k l n m e r s : ℕ}

open Twelve375 (Jet)
variable {t : Jet K}

theorem Side.project_parity (h : Side e P) : Congruent (project e P) 2 e := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  have hh := h.cap _ hv
  rw [wt_dir] at hh
  rw [idx_left,idx_right,wt_dir,Nat.ModEq]
  omega

theorem shifted_congruent (h : Congruent P 2 e) (t : Jet K) :
    Congruent (subst (x K) (move t) P) 2 e := by
  have h₁ := h.shift (l := 11) (z := t.e) (.inr (by decide))
  have h₂ := h₁.shift (l := 9) (z := t.d) (.inr (by decide))
  have h₃ := h₂.shift (l := 7) (z := t.c) (.inr (by decide))
  have h₄ := h₃.shift (l := 5) (z := t.b) (.inr (by decide))
  have h₅ := h₄.shift (l := 3) (z := t.a) (.inr (by decide))
  simpa only [subst_subst,shiftY,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,move] using h₅

theorem out_border (t : Jet K) (e : ℕ) (P : Plane K) :
    border (out t e P) = border (project e P) := by
  simp [out,move,border_subst]

theorem Side.leading (h : Side e P) (t : Jet K) : entry (out t e P) 0 e ≠ 0 := by
  rw [entry,← border_coeff,out_border,border_coeff,← entry,project,
    h.cap.dir_entry (i:=0) (by decide) (by omega),entry,← border_coeff,
    h.bound.turn_border_eq,Polynomial.coeff_reflect,Polynomial.revAt_le (by omega),
    show e*5-e = e*4 by omega,border_coeff]
  exact mem_support_iff.mp h.start.mem

theorem Side.floor (h : Side e P) : Polynomial.X^e ∣ slice (project e P) 0 := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  rw [slice_coeff,entry]
  by_contra hn
  obtain ⟨d,hd,he⟩ := reindex_hit (mem_support_iff.mpr hn)
  obtain ⟨v,hv,rfl⟩ := turn_hit hd
  have ht := h.bound _ hv
  rw [wt_ordinary,degree_pair] at ht
  rw [idx_eq_iff,wt_dir,idx_left,idx_right,wt_ordinary,degree_pair] at he
  omega

theorem Side.origin (h : Side e P) (he : 0 < e) (t : Jet K) :
    entry (out t e P) 0 0 = 0 := by
  have hh := Polynomial.X_pow_dvd_iff.mp h.floor 0 he
  rwa [entry,← border_coeff,out_border,border_coeff,← entry,← slice_coeff]

end J2.NineSixteen

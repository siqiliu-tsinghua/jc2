module

public import J2.Five357.Regular
public import J2.Residue.Unpad
public import J2.Coefficients.Plane

/-! # Weight bounds and the two extreme coefficients -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue

variable {K : Type*} [Field K] {P A : Plane K} {r E : ℕ} {δ μ η ν : K}

theorem Pull.nonzero (h : Pull E δ P A) (hp : Bound (dir 1 1) P (↑(2*E:ℕ)))
    (hv : idx 0 (2*E) ∈ P.support) : (border A).eval 0 ≠ 0 := by
  intro he
  have hu : border (push δ (invert 1 (2*E) P)) = 0 := by
    rw [← h,map_mul,line,border_subst]
    simp [he]
  have hh : border (invert 1 (2*E) P) = 0 := by
    have hm : border.comp (push δ) = border := by
      ext i : 1
      fin_cases i
      · change border (push δ (x K)) = border (x K)
        simp [push]
      · change border (push δ (y K)) = border (y K)
        simp [push]
    rw [← hm]
    exact hu
  have ht := hp.reindex_entry (i := 0) (j := 2*E) (u := 0) (by omega)
  simp only [invert,Nat.cast_one,mul_one] at hh
  rw [entry,← border_coeff,hh,Polynomial.coeff_zero] at ht
  exact MvPolynomial.mem_support_iff.mp hv ht.symm

def shifted (μ η ν : K) := subst (x K) (C ν+C μ*x K+C η*x K^2+y K)

theorem shifted_zoom (P : Plane K) (μ η ν : K) :
    zoom 3 1 (shifted μ η ν P) = change μ η ν P := by
  simp [zoom,shifted,subst_subst,change,turn]

theorem change_top (hw : Bound (dir 3 10) A (↑(10*r:ℕ)))
    (hn : (border A).eval 0 ≠ 0) (he : change μ η ν A = x K^(3*r)*P) :
    entry P 0 r ≠ 0 := by
  let B := shifted μ η ν A
  have h₁ : Bound (dir 3 10) B (↑(10*r:ℕ)) := by
    have hx := bound_x K (dir 3 10)
    exact hw.subst hx ((((bound_C _ _).mono (by decide)).add
      ((hx.C_mul μ).mono (by decide))).add (((hx.pow 2).C_mul η).mono (by decide)) |>.add
      (bound_y _ _))
  have h₂ : (border B).eval (-ν) ≠ 0 := by
    simpa [B,shifted,border_subst] using hn
  intro hz
  suffices border B = 0 by simp [this] at h₂
  ext j
  rw [Polynomial.coeff_zero,border_coeff]
  by_contra hj
  have hl := h₁ _ (MvPolynomial.mem_support_iff.mpr hj)
  rw [wt_dir,idx_left,idx_right] at hl
  have hh := entry_zoom 3 (by decide : 0 < 1) B 0 j
  unfold B at hh
  rw [shifted_zoom,he] at hh
  apply hj
  change entry (shifted μ η ν A) 0 j = 0
  rw [← hh]
  rcases (show j < r ∨ j = r by omega) with hj'|rfl
  · exact x_dvd_entry (dvd_mul_right _ _) (by omega) _
  exact (entry_pad P 0 j (3*j)).trans hz

theorem change_weight (hw : Bound (dir 3 10) A (↑(10*r:ℕ)))
    (he : change μ η ν A = x K^(3*r)*P) : Bound (dir 3 1) P r := by
  have hx := bound_x K (dir 3 1)
  have ht : Bound (dir 3 1) (turn μ η ν) 10 :=
    ((((bound_C _ _).mono (by decide)).add ((hx.C_mul μ).mono (by decide))).add
      (((hx.pow 2).C_mul η).mono (by decide))).add
        (((hx.pow 3).mul (bound_y _ _)).mono (by decide))
  have hh : Bound (dir 3 1) (change μ η ν A) (↑(10*r:ℕ)) := hw.subst hx ht
  rw [he] at hh
  intro m hm
  have h₁ : entry (x K^(3*r)*P) (m 0+3*r) (m 1) ≠ 0 := by
    rw [entry_pad,entry,idx_eta]
    exact mem_support_iff.mp hm
  have h₂ := hh _ (mem_support_iff.mpr h₁)
  rw [wt_dir,idx_left,idx_right] at h₂
  rw [wt_dir]
  omega

end J2.Five357

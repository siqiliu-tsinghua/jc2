module

public import J2.Residue.Dilate
public import J2.Residue.Two

/-! # Rescaling a vanishing coefficient on a split face -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {m N i : ℕ} {a : K}

theorem AtIndex.scale_zero (h : AtIndex P Q m N i 0) (ha : a ≠ 0) (b : K) :
    AtIndex (C a*P) (C b*Q) m N i 0 := by
  obtain ⟨B,R,hp,he⟩ := h
  have ht := hp.scale 1 (one_ne_zero : (1:K) ≠ 0) ha b
  have hr : entry (dilate 1 1 (b/(a*(1:K)^m)) R) i (m-1) = 0 := by
    rw [entry_dilate,he,mul_zero]
  simpa only [dilate,map_one,one_mul,subst_id] using
    (show AtIndex (dilate 1 1 a P) (dilate 1 1 b Q) m N i 0 from ⟨_,_,ht,hr⟩)

end J2.Residue

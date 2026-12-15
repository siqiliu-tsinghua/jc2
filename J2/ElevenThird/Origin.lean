module

public import J2.ElevenThird.Joint
public import J2.ElevenThird.Shear
public import J2.ElevenFive.Read
public import J2.Coefficients.Third

/-! # Extracting all three rows from the original chart -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial Moment Residue Light ElevenFive

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}


theorem third_row (he : localJac 3 5 P Q = MvPolynomial.C J*y K^2) :
    Third (border P) (border Q) (coeffX P 1) (coeffX Q 1) (coeffX P 2) (coeffX Q 2)
      (coeffX P 3) (coeffX Q 3) := by
  rw [show MvPolynomial.C J*y K^2 = x K^0*vertical (C J*X^2) by simp] at he
  have h₃ := congrArg (fun p => coeffX p 3) he
  rw [coeffX_x_vertical] at h₃
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h₃
  norm_num [Third,row₃,mixed,pair] at h₃ ⊢
  linear_combination h₃

theorem translate {u : Polynomial K} (hu : u.eval 0 = 0) (hz : u.coeff 3 = 0) (P : Plane K) :
    shear₃ (border P) (coeffX P 1) (coeffX P 2) (coeffX P 3)
      (coeffX (translateY u P) 3) (u.coeff 1) (u.coeff 2) := by
  simpa only [shear₃,hz,map_zero,mul_zero,zero_mul,add_zero] using translateY_third hu P

theorem origin [CharZero K] [IsAlgClosed K] (h : Data P Q R f J) :
    ∃ A B p N Z W c d, Angle A B (-J) ∧ Flow A p N Z W c d ∧ Condition A p N W c d := by
  obtain ⟨U,V,S,h,hq',hp'⟩ := h.lower
  have ht := h.end_form.1
  have hp : Frame 3 U := ⟨⟨hp',h.table.monic.bound⟩,ht.first⟩
  have hq : Frame 5 V := ⟨⟨hq',h.table.second.axis_of_level (by decide)⟩,ht.second⟩
  obtain ⟨u,hu,hz,hb⟩ := width h hp (h.far hp' hq')
  obtain ⟨β,hβ,hf⟩ := h.shape
  have h₁ := h.first.trans (congrArg (· ^ 3) hf)
  have h₂ := h.second.trans (congrArg (· ^ 5) hf)
  have he := frame_equation h hp hq
  obtain ⟨h₀,hl,hs⟩ := raw_rows he
  have ha : Angle (border (angular 3 U)) (border (angular 5 V)) (-J) :=
    ⟨hp.degree h₁ hβ,hq.degree h₂ hβ,by simpa [X_dvd_iff] using hp.vanish (i := 0) (by decide),
      by simpa using hq.double (i := 0) (by decide),neg_ne_zero.mpr h.jn,h₀⟩
  dsimp only at hb
  rw [translateY_border hu,translateY_first hu] at hb
  obtain ⟨N,Z,W,hh⟩ := joint ha (X_dvd_iff.mpr (hp.vanish (by decide))) (hq.double (by decide))
    (X_dvd_iff.mpr (hq.vanish (by decide))) (X_dvd_iff.mpr (hq.vanish (by decide)))
    (hp.vertical.horizontal_degree 1) (hp.first_top h₁ hβ) hl hs (third_row he)
    (translateY_second hu _) (translate hu hz _) hb.1 hb.2
  exact ⟨_,_,_,_,_,_,_,_,ha,hh⟩

end J2.ElevenThird

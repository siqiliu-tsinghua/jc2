module

public import J2.ElevenFive.Flow
public import J2.ElevenFive.Pull
public import J2.Coefficients.Translation

/-! # Recovering the differential system from the translated width bound -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial Moment Residue Light

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

theorem raw_rows (he : localJac 3 5 P Q = MvPolynomial.C J*y K^2) :
    5*derivative (border P)*border Q-3*border P*derivative (border Q) = C (-J)*X^2 ∧
    Variation 7 (border P) (border Q) (coeffX P 1) (coeffX Q 1) ∧
    Second (border P) (border Q) (coeffX P 1) (coeffX Q 1) (coeffX P 2) (coeffX Q 2) := by
  have hb := congrArg border he
  rw [border_localJac,map_mul,border_C,map_pow,border_y] at hb
  push_cast at hb
  refine ⟨by rw [map_neg]; linear_combination -hb,?_⟩
  rw [show MvPolynomial.C J*y K^2 = x K^0*vertical (C J*X^2) by simp] at he
  have h₁ := congrArg (fun p => coeffX p 1) he
  have h₂ := congrArg (fun p => coeffX p 2) he
  rw [coeffX_x_vertical] at h₁ h₂
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h₁ h₂
  norm_num at h₁ h₂
  unfold Variation Second
  push_cast
  constructor
  · linear_combination h₁
  · linear_combination h₂

theorem Column.extract_at [CharZero K] (h : Column P Q f J)
    (hp : Frame 3 P) (hq : Frame 5 Q) {u : Polynomial K} (hu : u.eval 0 = 0)
    (hb : let U := translateY u (angular 3 P)
      (3*border U*coeffX U 2 - coeffX U 1^2).natDegree ≤ 16) :
    ∃ A B p N Z W, Angle A B (-J) ∧ Flow A p N Z W (u.coeff 1) (u.coeff 2) := by
  obtain ⟨β,hβ,hf⟩ := h.shape
  have h₁ := h.first.trans (congrArg (· ^ 3) hf)
  have h₂ := h.second.trans (congrArg (· ^ 5) hf)
  obtain ⟨h₀,hl,hs⟩ := raw_rows (h.frame_equation hp hq)
  have ha : Angle (border (angular 3 P)) (border (angular 5 Q)) (-J) :=
    ⟨hp.degree h₁ hβ,hq.degree h₂ hβ,by simpa [X_dvd_iff] using hp.vanish (i := 0) (by decide),
      by simpa using hq.double (i := 0) (by decide),neg_ne_zero.mpr h.jn,h₀⟩
  dsimp only at hb
  rw [translateY_border hu,translateY_first hu] at hb
  obtain ⟨N,Z,W,hf⟩ := ha.flow (X_dvd_iff.mpr (hp.vanish (by decide))) (hq.double (by decide))
    (X_dvd_iff.mpr (hq.vanish (by decide))) (hp.vertical.horizontal_degree 1) (hp.first_top h₁ hβ) hl hs
    (translateY_second hu _) hb
  exact ⟨_,_,_,_,_,_,ha,hf⟩

theorem Data.extract [CharZero K] [IsAlgClosed K] (h : Data P Q R f J) :
    ∃ A B p N Z W c d, Angle A B (-J) ∧ Flow A p N Z W c d := by
  obtain ⟨U,V,S,h,hq',hp'⟩ := h.lower
  have ht := h.end_form.1
  have hp : Frame 3 U := ⟨⟨hp',h.table.monic.bound⟩,ht.first⟩
  have hq : Frame 5 V := ⟨⟨hq',h.table.second.axis_of_level (by decide)⟩,ht.second⟩
  obtain ⟨u,hu,hb⟩ := h.width hp (h.far hp' hq')
  obtain ⟨A,B,p,N,Z,W,ha,hf⟩ := h.column.extract_at hp hq hu hb
  exact ⟨A,B,p,N,Z,W,_,_,ha,hf⟩

end J2.ElevenFive

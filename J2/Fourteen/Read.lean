module

public import J2.Fourteen.Flow
public import J2.Fourteen.Width
public import J2.Coefficients.Translation

/-! # Recovering the first two variations and the five actual coefficients -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

theorem Frame.first_top [CharZero K] (h : Frame 4 P)
    (hp : border P = (X^14*(X-C β))^4) (hβ : β ≠ 0) :
    (coeffX (angular 4 P) 1).coeff 12 ≠ 0 := by
  rw [coeffX_coeff,← slice_coeff,h.slice hp]
  have hz := congrArg (fun p => p.eval 0) (derivative_pow (X-C β) 4)
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hz
  simp at hz
  rw [hz]
  norm_num [hβ]

theorem raw_rows (he : localJac 4 5 P Q = MvPolynomial.C J*y K) :
    5*derivative (border P)*border Q-4*border P*derivative (border Q) = C (-J)*X ∧
    Variation 8 (border P) (border Q) (coeffX P 1) (coeffX Q 1) ∧
    Second (border P) (border Q) (coeffX P 1) (coeffX Q 1) (coeffX P 2) (coeffX Q 2) := by
  have hb := congrArg border he
  rw [border_localJac,map_mul,border_C,border_y] at hb
  push_cast at hb
  refine ⟨by rw [map_neg]; linear_combination -hb,?_⟩
  rw [show MvPolynomial.C J*y K = x K^0*vertical (C J*X) by simp] at he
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

def test (A p Z : K[X]) (v c d : K) : K[X] :=
  4*A*(Z+move v 3 p+2*C c*derivative p+2*C d*derivative A+C c^2*derivative (derivative A))-
    3*(p+C c*derivative A)^2

theorem Regular.extract [CharZero K] [IsAlgClosed K] (h : Regular P Q f J) :
    ∃ A B p Z W v c d, Terminal A B (-J) ∧ Layer A p Z W v ∧ (test A p Z v c d).natDegree ≤ 18 := by
  obtain ⟨hp,hq⟩ := h.frames
  obtain ⟨u,hu,hw⟩ := h.width
  obtain ⟨β,hβ,hf⟩ := h.shape
  have h₁ := h.first.trans (congrArg (· ^ 4) hf)
  have h₂ := h.second.trans (congrArg (· ^ 5) hf)
  obtain ⟨h₀,hl,hs⟩ := raw_rows (frame_equation h.toMarked hp hq)
  have ha : Terminal (border (angular 4 P)) (border (angular 5 Q)) (-J) :=
    ⟨hp.degree h₁ hβ,hq.degree h₂ hβ,by simpa [X_dvd_iff] using hp.vanish (i := 0) (by decide),
      by simpa [X_dvd_iff] using hq.vanish (i := 0) (by decide),neg_ne_zero.mpr h.jn,h₀⟩
  obtain ⟨v,W,hv⟩ := ha.layers (X_dvd_iff.mpr (hp.vanish (by decide)))
    (X_dvd_iff.mpr (hq.vanish (by decide))) (X_dvd_iff.mpr (hp.vanish (by decide)))
    (X_dvd_iff.mpr (hq.vanish (by decide))) (hp.vertical.horizontal_degree _)
    (hp.vertical.horizontal_degree _) (hp.first_top h₁ hβ) hl hs
  dsimp only at hw
  rw [translateY_border hu,translateY_first hu] at hw
  refine ⟨_,_,_,_,_,_,u.coeff 1,u.coeff 2,ha,hv,?_⟩
  unfold test
  convert hw using 2
  linear_combination -4*border (angular 4 P)*(translateY_second hu (angular 4 P))

end J2.Fourteen

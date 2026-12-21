module

public import J2.TwentyFour396.Upper
import J2.TwinTwelve.Degree

/-! # Five quadratic estimates for the translated cube root -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {b d l v : K} {f g r L : K[X]}

theorem joint_degree (hb : b ≠ 0) : (joint b).natDegree = 2 := by
  apply le_antisymm
  · unfold joint
    compute_degree
  exact le_natDegree_of_ne_zero (by simp [joint,hb,coeff_X_pow,coeff_one])

variable [CharZero K]

private theorem degree_first (hf : f.natDegree = 2) (h : (3*f^2*g).natDegree ≤ 6) :
    g.natDegree ≤ 2 := by
  have hn : f ≠ 0 := ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)
  have he : (3*f^2).natDegree = 4 := by
    rw [natDegree_mul (by norm_num) (pow_ne_zero _ hn),natDegree_pow,hf]
    norm_num
  exact TwinTwelve.bound_of_mul he (by decide) h

private theorem degree_next (hf : f.natDegree = 2)
    (h : (3*f^2*g+r).natDegree ≤ 6) (hr : r.natDegree ≤ 6) : g.natDegree ≤ 2 := by
  apply degree_first hf
  simpa using (natDegree_sub_le _ _).trans (max_le h hr)

theorem corrected_degree (hp : Bound (dir 1 0) P 9) (hd : x K^6 ∣ P-Q^3)
    (ht : Bound (dir 0 1) (translated L P) 6) (hq : (border Q).natDegree = 2) :
    let u := corrected L (coeffX Q)
    (u 1).natDegree ≤ 2 ∧ (u 2).natDegree ≤ 2 ∧ (u 3).natDegree ≤ 2 ∧
    (u 4).natDegree ≤ 2 ∧ (u 5).natDegree ≤ 2 := by
  have h₀ : (corrected L (coeffX Q) 0).natDegree = 2 := by simpa [corrected] using hq
  have h₁ := upper_bound hp hd ht (by decide : 4 ≤ 8)
  have h₂ := upper_bound hp hd ht (by decide : 4 ≤ 7)
  have h₃ := upper_bound hp hd ht (by decide : 4 ≤ 6)
  have h₄ := upper_bound hp hd ht (by decide : 4 ≤ 5)
  have h₅ := upper_bound hp hd ht (by decide : 4 ≤ 4)
  rw [upper_one] at h₁
  rw [upper_two] at h₂
  rw [upper_three] at h₃
  rw [upper_four] at h₄
  rw [upper_five] at h₅
  have h1 : (corrected L (coeffX Q) 1).natDegree ≤ 2 := degree_first h₀ h₁
  have h2 : (corrected L (coeffX Q) 2).natDegree ≤ 2 := degree_next h₀ h₂ (by compute_degree; omega)
  have h3 : (corrected L (coeffX Q) 3).natDegree ≤ 2 := degree_next h₀ h₃ (by compute_degree; omega)
  have h4 : (corrected L (coeffX Q) 4).natDegree ≤ 2 := degree_next h₀ h₄ (by compute_degree; omega)
  have h5 : (corrected L (coeffX Q) 5).natDegree ≤ 2 := degree_next h₀ h₅ (by compute_degree; omega)
  exact ⟨h1,h2,h3,h4,h5⟩

theorem read_quadratic (hp : Bound (dir 1 0) P 9) (hd : x K^6 ∣ P-Q^3)
    (ht : Bound (dir 0 1) (translated (shift d l v) P) 6)
    (hq : border Q = joint b) (hb : b ≠ 0) :
    Quadratic (coeffX Q) b d l v := by
  have hg := corrected_degree hp hd ht (by rw [hq,joint_degree hb])
  simp only [corrected,coeffX_zero,hq] at hg
  obtain ⟨h1,h2,h3,h4,h5⟩ := hg
  exact ⟨by rw [coeffX_zero,hq],h1,h2,h3,h4,h5⟩

end J2.TwentyFour396

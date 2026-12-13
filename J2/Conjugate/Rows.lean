module

public import J2.Conjugate.Project
public import J2.Conjugate.Angle
public import J2.Quintic.Shift

/-! # The conjugate pair has the same uncorrected angular equations -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Conjugate
open Eleven Residue

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {n m l k i j : ℕ}
  {d e : Exponent} {J c z : K} {f : Polynomial K}

theorem truncated_equation (hp : Bound (inward 1 4) P (-33))
    (hq : Bound (inward 1 4) Q (-44))
    (hj : localJac 9 12 P Q = C J*x K^19) :
    x K^3 ∣ localJac 3 4 (project 3 P) (project 4 Q)-C J*y K := by
  have hh := project_local (n := 3) (m := 4) (l := 3) hp hq (by decide) (by decide)
  have he : logJac (3*↑(3:ℕ)) (3*↑(4:ℕ)) P Q = monomial (idx 19 1) J := by
    rw [logJac,monomial_pair,idx_left,idx_right,pow_one]
    norm_num
    rw [hj]
    ring
  rw [he,project_term,show atIndex (3+4) (idx 19 1) = idx 0 2 by norm_num [atIndex,height],
    monomial_pair,idx_left,idx_right,pow_zero,one_mul] at hh
  refine x_pow_cancel (P := y K) (by simp) ?_
  rwa [mul_sub,← logJac,show y K*(C J*y K) = C J*y K^2 by ring]

theorem rule [CharZero K] [IsAlgClosed K] {γ : ℕ} {D : Polynomial K}
    (h : Data γ P Q R f J) (hc : c ≠ 0)
    (he : let A := border (project 3 P)
          Polynomial.X*D = Polynomial.X*coeffX (project 3 P) 2 +
            Polynomial.C c*(2*Polynomial.X*Polynomial.derivative A-3*A))
    (hb : (3*border (project 3 P)*D-coeffX (project 3 P) 1^2).natDegree ≤ 12) : False := by
  have h₁ := h.tie.first
  have h₂ := h.tie.second
  obtain ⟨β,hβ,hf⟩ := h.shape
  obtain ⟨h₀,hl,hs⟩ := raw_rows (truncated_equation (J := J) h₁ h₂ h.equation)
  have ha : Angle (border (project 3 P)) (border (project 4 Q)) (-J) :=
    ⟨project_degree (by decide) h₁ (by rw [h.first,hf]) hβ,
      project_degree (by decide) h₂ (by rw [h.second,hf]) hβ,
      by simpa using project_vanish P (i := 0) (n := 3) (by decide),
      by simpa using project_vanish Q (i := 0) (n := 4) (by decide),neg_ne_zero.mpr h.jn,h₀⟩
  exact exclude ha (project_vanish _ (by decide)) (project_vanish _ (by decide))
    (project_vanish _ (by decide)) (project_vanish _ (by decide)) hl hs
    ((project_bound P 3).horizontal_degree _) ((project_bound P 3).horizontal_degree _) hc he hb

def direct (n : ℕ) := reindex (K := K) (inward 1 4) (-↑(11*n:ℕ)) 0

theorem direct_term (n : ℕ) (d : Exponent) (c : K) :
    direct n (monomial d c) = monomial (idx (height n d) (d 0)) c := by
  rw [direct,reindex_monomial,wt_inward,height]
  congr 3
  omega

theorem read_term (i j k : ℕ) (a : K) :
    coeffX (monomial (idx i j) a) k =
      if k = i then Polynomial.C a*Polynomial.X^j else 0 := by
  rw [show monomial (idx i j) a = x K^i*vertical (Polynomial.C a*Polynomial.X^j) by
    rw [monomial_pair,idx_left,idx_right,map_mul,map_pow,vertical_C,vertical_X]; ring,
    coeffX_x_vertical]

theorem direct_row (P : Plane K) (hi : i < n) :
    coeffX (direct n P) i = Polynomial.reflect (3*n) (coeffX (project n P) i) := by
  rw [P.as_sum,map_sum,map_sum,coeffX_sum,coeffX_sum]
  have hs {ι : Type} (s : Finset ι) (g : ι → Polynomial K) :
      Polynomial.reflect (3*n) (∑ a ∈ s, g a) = ∑ a ∈ s, Polynomial.reflect (3*n) (g a) := by
    ext k
    simp [Polynomial.coeff_reflect,Polynomial.finsetSum_coeff]
  rw [hs]
  apply Finset.sum_congr rfl
  intro d _
  rw [direct_term,project_term,atIndex,read_term,read_term]
  split
  · rename_i he
    have hd : d 0 ≤ 3*n := by unfold height at he; omega
    rw [Polynomial.reflect_C_mul_X_pow,Polynomial.revAt_le (by omega),Nat.sub_sub_self hd]
  · rw [Polynomial.reflect_zero]

end J2.Conjugate

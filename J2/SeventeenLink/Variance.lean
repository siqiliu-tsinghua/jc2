module

public import J2.SeventeenLink.Euler

/-! # An exterior bound for the second variation -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}

theorem nat_bound {w : Weight} {d : ℤ} (h : Bound w W d) (n : ℕ) :
    Bound w ((n:Plane K)*W) d := by
  rw [← map_natCast (MvPolynomial.C : K →+* Plane K)]
  exact h.C_mul _

def variance (A B H : Plane K) := (12:Plane K)*(A*H)-11*(B*B)

private theorem variance_rows (P : Plane K) :
    let R := variance P (radial 12 P) (radial 11 (radial 12 P))
    x K^2 ∣ R ∧ coeffX R 2 = 24*border P*coeffX P 2-11*(coeffX P 1)^2 := by
  intro R
  have hr (i : ℕ) : coeffX R i =
      12*coeffX (P*radial 11 (radial 12 P)) i-11*coeffX (radial 12 P*radial 12 P) i := by
    unfold R variance
    rw [coeffX_sub]
    exact congrArg₂ (· - ·) (coeffX_nat 12 _ i) (coeffX_nat 11 _ i)
  have h₀ : coeffX R 0 = 0 := by
    rw [hr,coeffX_mul,coeffX_mul]
    norm_num [Finset.sum_range_succ,coeffX_radial,← coeffX_zero]; ring
  have h₁ : coeffX R 1 = 0 := by
    rw [hr,coeffX_mul,coeffX_mul]
    norm_num [Finset.sum_range_succ,coeffX_radial,← coeffX_zero]; ring
  refine ⟨dvd_succ_of_coeffX (dvd_succ_of_coeffX (by simp) h₀) h₁,?_⟩
  rw [hr,coeffX_mul,coeffX_mul]
  norm_num [Finset.sum_range_succ,coeffX_radial,← coeffX_zero]; ring

/-- Combining the first and second Euler differences cancels two rows.
The remaining variance has eight missing highest coefficients. -/
theorem Gap.variance_degree (h : Gap 27 1 21 27 3 U V P Q)
    (hf : f.eval 0 = 1) (ht : Bound (inward 4 1) (translateY f U) (-48)) :
    (24*border P*coeffX P 2-11*(coeffX P 1)^2).natDegree ≤ 78 := by
  let W := variance U (cut 54 U) (cut 53 (cut 54 U))
  have hu : Bound (dir 1 1) U (↑(54:ℕ)) := h.left
  have hb := cut_bound hu
  have hc := cut_bound (n := 53) hb
  have hw : Bound (dir 1 1) W (↑(106:ℕ)) :=
    (nat_bound (hu.mul hc) 12).sub (nat_bound (hb.mul hb) 11)
  have hv := cut_deep ht 54
  have he := cut_deep hv 53
  have hw' : Bound (inward 4 1) (translateY f W) (-88) := by
    unfold W variance
    simp only [map_sub,map_mul,map_ofNat]
    exact (nat_bound (ht.mul he) 12).sub (nat_bound (hv.mul hv) 11)
  have h₀ : zoom 1 1 U = x K^42*P := h.first
  have h₁ : zoom 1 1 (cut 54 U) = x K^42*radial 12 P := cut_zoom h₀ 54
  have h₂ : zoom 1 1 (cut 53 (cut 54 U)) = x K^42*radial 11 (radial 12 P) := cut_zoom h₁ 53
  have hz : zoom 1 1 W = x K^84*variance P (radial 12 P) (radial 11 (radial 12 P)) := by
    unfold W variance
    simp only [map_sub,map_mul,map_ofNat,h₀,h₁,h₂]
    ring
  obtain ⟨hR,hr⟩ := variance_rows P
  rw [← hr]
  exact window hf hw (m := 88) hw' hz hR (k := 8) (by decide) rfl

end J2.SeventeenLink

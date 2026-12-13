module

public import J2.Poles.SevenRegular
public import J2.Poles.FourCases
public import J2.Transfer.Coefficient
public import J2.Transfer.Regular

/-! # Common quadratic coordinates for the two conjugate centres -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : Polynomial K} {J z : K} {γ : ℕ}

namespace Seven
variable (h : Data 3 5 3 2 12 γ P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem at_two (hp : Bound (dir 2 1) P 36) (hq : Bound (dir 2 1) Q 60) (z : K) :
    localJac 18 30 (center z (reindex (dir 2 1) 36 1 P))
      (center z (reindex (dir 2 1) 60 1 Q)) = C (-2*J)*x K^51 := by
  have hw : inward (-1) (-2) = dir 2 1 := by ext i; fin_cases i <;> simp
  have hu : Bound (inward (-1) (-2)) P 36 := hw.symm ▸ hp
  have hv : Bound (inward (-1) (-2)) Q 60 := hw.symm ▸ hq
  have he := inward_source (E := 9) (F := 15) (n := 22) hu hv h.equation
  rw [hw] at he
  norm_num at he
  rw [center,localJac_subst_y,he]
  simp [y]

theorem pair (hγ : 0 < γ) (hz : f.rootMultiplicity 0 = 7)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1) (hp : QuadraticPair P 36 9) :
    False := by
  obtain ⟨hp,z,hn,hr,hd⟩ := hp
  obtain ⟨guide,order⟩ := h.outer_orders (by decide) (by decide) (by decide) (z := 0)
    (by omega) (by omega)
  have hl : Bound (dir 2 1) P 36 := by simpa [Level] using hp
  have ht : Top (dir 2 1) P 36 := top_of_mem hl order.vertex (by simp [wt_idx])
  have hq : Bound (dir 2 1) Q 60 := by
    obtain ⟨b,hb⟩ := top_exists (dir 2 1) (show Q ≠ 0 from fun he =>
      (pow_ne_zero _ h.monic.ne_zero) (by rw [← h.second,he,map_zero]))
    have := guide (by decide) (by decide) ht hb
    exact hb.bound.mono (by omega)
  let v : Arc K := ⟨2,1,1,y K+C z,z,by decide,by decide,by decide,by simp,by simp [y]⟩
  have hv : Starts (center z (reindex (dir 2 1) 36 1 P)) 18 := by
    rw [← show (faceCol (dir 2 1) 36 P).rootMultiplicity z = 18 from hr]
    exact v.starts ht
  have hx := Arc.counterpart hv (by decide) (l := 1) rfl (by decide)
    (at_two h hl hq z) (by decide) (mul_ne_zero (by norm_num) h.jn) hd
  obtain ⟨U,he,hu⟩ := QuadraticChart.express_lift (m := 18) hn hl hd
  obtain ⟨V,he',hv⟩ := QuadraticChart.express_lift (m := 30) hn hq hx
  obtain ⟨_,A,B,t,ha⟩ := h.seven_moments hγ (by decide) hz hs
  have h₀ : (border Q).coeff 60 = 1 := by
    rw [h.second,← (show (f^5).natDegree = 60 by rw [Polynomial.natDegree_pow,h.degree])]
    exact (h.monic.pow 5).coeff_natDegree
  exact ha (QuadraticChart.third_zero hq h₀ he hu he' hv t.wa t.divA)

end Seven

end J2.TwoTwentyFive

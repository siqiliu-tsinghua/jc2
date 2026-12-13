module

public import J2.OneNinetySix.Head

/-! # Eliminating the two remaining leading coefficients -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}
  {a b z r s u v w c d t D E J : K}

theorem Head.next_ne (g : Head a b z r s u v w J) (hj : J ≠ 0) : a ≠ 0 := by
  rintro rfl
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_,h₇,h₈⟩ := g
  have hr : r = 0 := by linear_combination h₁/4
  have hs : s = 7*b/4 := by linear_combination h₂/8
  rw [hr,hs] at h₃ h₄
  have hu : u = 7*z/4 := by linear_combination h₃/12
  have hv : v = 21*b^2/32 := by linear_combination h₄/16
  rw [hu,hs] at h₅
  have hw : w = 21*b*z/16 := by linear_combination h₅/20
  rw [hv,hw] at h₇
  have hz : b^2*z = 0 := by linear_combination 32/147*h₇
  have hn : z*w ≠ 0 := h₈.trans_ne hj
  rw [hw] at hn
  rcases mul_eq_zero.mp hz with h|h
  · simp [sq_eq_zero_iff.mp h] at hn
  · simp [h] at hn

theorem Actual.setup (g : Actual P Q c d t D E J) :
    ∃ (U V : Plane K) (c d t D E J : K), Setup U V c d t D E J := by
  obtain ⟨F,G,j,h⟩ := g.monic
  exact h.scale (h.head.next_ne h.jn)

def septic (b : K) :=
  924844032*b^7-2504785920*b^6+2817884160*b^5-1719029760*b^4+
    616752640*b^3-130536000*b^2+15127560*b-741975

def slope (b : K) := -21504*b^2+16128*b-2800
def intercept (b : K) := 7168*b^3-6720*b^2+2016*b-195

theorem Head.eliminate (g : Head 1 b z r s u v w J) :
    septic b = 0 ∧ slope b*z+intercept b = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := g
  have hr : r = 7/4 := by linear_combination h₁/4
  rw [hr] at h₂ h₃ h₄
  have hs : s = 21/32+7*b/4 := by linear_combination h₂/8
  rw [hs] at h₃ h₄ h₅
  have hu : u = -7/128+21*b/16+7*z/4 := by linear_combination h₃/12
  rw [hu] at h₄ h₅ h₆
  have hv : v = 35/2048-21*b/128+21*z/16+21*b^2/32 := by linear_combination h₄/16
  rw [hv] at h₅ h₆ h₇
  have hw : w = -63/8192+35*b/512-21*z/128-21*b^2/128+21*b*z/16 := by
    linear_combination h₅/20
  rw [hw] at h₆ h₇
  have hf : 6144*z^2+(640-3072*b)*z-512*b^3+960*b^2-360*b+39 = 0 := by
    linear_combination -8192/21*h₆
  have hl : slope b*z+intercept b = 0 := by
    unfold slope intercept
    linear_combination -32768/7*h₇ - 5*hf
  refine ⟨?_,hl⟩
  have hh : -256*septic b = 0 := by
    unfold septic slope intercept at *
    linear_combination (-21504*b^2+16128*b-2800)^2*hf -
      (6144*((-21504*b^2+16128*b-2800)*z-(7168*b^3-6720*b^2+2016*b-195))+
       (640-3072*b)*(-21504*b^2+16128*b-2800))*hl
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

omit [CharZero K] in
theorem Setup.head_eq (g : Setup P Q c d t D E J) :
    Head 1 (entry P 0 2) (entry P 0 1)
      (entry Q 0 6) (entry Q 0 5) (entry Q 0 4) (entry Q 0 3) (entry Q 0 2) J := by
  simpa only [g.next] using g.toMonicPair.head

end J2.OneNinetySix

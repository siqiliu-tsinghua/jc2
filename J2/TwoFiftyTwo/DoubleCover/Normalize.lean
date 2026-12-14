module

public import J2.TwoFiftyTwo.DoubleCover.Frame

/-! # Two independent dilations of the cubic and its quartic remainder -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open MvPolynomial

variable {K : Type*} [Field K] {P Q H N T : Plane K} {a b c d t D E J k : K}

def Standard (a b : K) := a = 1 ∨ a = 0 ∧ b = 1

def Short (l h : K) := h = 1 ∨ h = 0 ∧ (l = 1 ∨ l = 0)

structure Normal (H N T : Plane K) (c d t D E J : K) : Prop extends Frame H N T c d t D E J where
  top : Standard (entry H 0 2) (entry H 0 1)
  low : Short (entry N 0 1) (entry N 0 2)

theorem Frame.scale (g : Frame H N T c d t D E J) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ j, Frame (dilate u v (v^3)⁻¹ H) (dilate u v ((v^6)⁻¹*u^2) N)
      (dilate u v ((v^9)⁻¹*u^4) T) (c*u^3/v) (d*u^2/v) (t*u^4/v)
      (D*u^8/v^2) (E*u^9/v^2) j := by
  obtain ⟨P,Q,k,h,hp,hq⟩ := g.pair
  obtain ⟨j,hj⟩ := h.scale hu hv
  refine ⟨j,⟨g.h.bound.dilate _ _ _,?_,?_,?_,?_⟩,
    ⟨g.n.bound.dilate _ _ _,?_,?_,?_,?_⟩,g.bound.dilate _ _ _,
    _,_,(v^6)⁻¹*k*u^6,hj,?_,?_⟩
  · simp [entry_dilate,g.h.unit,hv]
  · simp [entry_dilate,g.h.zero]
  · simp [entry_dilate,g.h.short]
  · simp [entry_dilate,g.h.nz,hv]
  · simp [entry_dilate,g.n.n₀₃]
  · simp [entry_dilate,g.n.n₀₄]
  · simp [entry_dilate,g.n.n₁₃]
  · simp [entry_dilate,g.n.n₄₀]
  · simp only [dilate,hp,← inv_pow,map_mul,map_add,map_pow,subst_C,subst_x]
    ring
  · have he := congrArg (subst (C u*x K) (C v*y K)) hq
    simp only [dilate,← inv_pow,map_mul,map_add,map_pow,subst_x,map_ofNat] at he ⊢
    linear_combination C v⁻¹^9*he

variable [IsAlgClosed K]

theorem standard (a : K) (hb : b ≠ 0) :
    ∃ v : K, v ≠ 0 ∧ Standard ((v^3)⁻¹*v^2*a) ((v^3)⁻¹*v*b) := by
  by_cases ha : a = 0
  · obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
    have hn : v ≠ 0 := fun h => hb (by rw [← hv,h];simp)
    refine ⟨v,hn,.inr ⟨by simp [ha],?_⟩⟩
    rw [← hv];field_simp
  exact ⟨a,ha,.inl (by field_simp)⟩

theorem short (l h : K) :
    ∃ u : K, u ≠ 0 ∧ Short (u^2*l) (u^2*h) := by
  have he (r : K) (hr : r ≠ 0) : ∃ u : K, u ≠ 0 ∧ u^2*r = 1 := by
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq r⁻¹ (by decide : 0 < 2)
    exact ⟨u,fun hz => inv_ne_zero hr (by rw [← hu,hz];simp),by rw [hu,inv_mul_cancel₀ hr]⟩
  by_cases hh : h = 0
  · by_cases hl : l = 0
    · exact ⟨1,one_ne_zero,by simp [Short,hl,hh]⟩
    obtain ⟨u,hu,hv⟩ := he l hl
    exact ⟨u,hu,.inr ⟨by simp [hh],.inl hv⟩⟩
  obtain ⟨u,hu,hv⟩ := he h hh
  exact ⟨u,hu,.inl hv⟩

theorem Frame.normalize (g : Frame H N T c d t D E J) :
    ∃ (A B R : Plane K) (c d t D E J : K), Normal A B R c d t D E J := by
  obtain ⟨v,hv,h₀⟩ := standard (entry H 0 2) g.h.nz
  obtain ⟨_,f⟩ := g.scale one_ne_zero hv
  obtain ⟨u,hu,h₁⟩ := short (entry (dilate 1 v ((v^6)⁻¹*1^2) N) 0 1)
    (entry (dilate 1 v ((v^6)⁻¹*1^2) N) 0 2)
  obtain ⟨_,w⟩ := f.scale hu one_ne_zero
  refine ⟨_,_,_,_,_,_,_,_,_,w,?_,?_⟩
  · simpa only [entry_dilate,one_pow,inv_one,pow_zero,pow_one,one_mul] using h₀
  · simpa only [entry_dilate,one_pow,inv_one,pow_zero,pow_one,one_mul,mul_one] using h₁

end J2.TwoFiftyTwo.DoubleCover

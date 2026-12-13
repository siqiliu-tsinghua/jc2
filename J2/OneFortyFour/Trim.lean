module

public import J2.OneFortyFour.Highest

/-! # Removing the free multiple of the first component -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.OneFortyFour

variable {K : Type*} [Field K] {P Q : Plane K} {z : K}

structure Trim (P Q : Plane K) : Prop extends Fixed P Q where
  free : entry Q 1 4 = 0

theorem Fixed.trim (h : Fixed P Q) : ∃ V, Trim P V := by
  let a := entry Q 1 4
  let V := Q-C a*(x K*P)
  have h₀ (j : ℕ) : entry V 0 j = entry Q 0 j := by
    rw [entry,← border_coeff]
    simp only [V,map_sub,map_mul,border_x,zero_mul,mul_zero,sub_zero,border_coeff,entry]
  have h₁ (i j : ℕ) : entry V (i+1) j = entry Q (i+1) j-a*entry P i j := by
    rw [show V = Q-C a*(x K*P) from rfl,entry_sub,entry_scale,← pow_one (x K),
      Residue.entry_pad]
  have he (i : ℕ) : entry V (i+1) (7+i) = entry Q (i+1) (7+i) := by
    rw [h₁,h.fst.vanish (by omega),mul_zero,sub_zero]
  have hv : Window 3 V := by
    refine ⟨h.snd.left.sub (((bound_x _ _).mul h.fst.left).C_mul _ |>.mono (by decide)),
      h.snd.right.sub (((bound_x _ _).mul h.fst.right).C_mul _ |>.mono (by decide)),
      (h₀ 0).trans h.snd.zero,(h₀ _).trans_ne h.snd.low,(he 2).trans_ne h.snd.high⟩
  have hj : Frame P V := by
    obtain ⟨J,W,hn,hw,hh⟩ := h.equation
    refine ⟨h.fst,hv,J,W,hn,hw,?_⟩
    rw [← hh]
    simp [V,localJac,radial,x]
    ring
  refine ⟨V,⟨⟨hj,h.p₁,h.p₂,h.p₃,h.p₄,?_,?_,?_,?_,?_,?_⟩,h.u₁,h.u₂,
    (he 0).trans h.v₁,(he 1).trans h.v₂,(he 2).trans h.v₃⟩,?_⟩
  · rw [h₀,h.q₁]
  · rw [h₀,h.q₂]
  · rw [h₀,h.q₃]
  · rw [h₀,h.q₄]
  · rw [h₀,h.q₅]
  · rw [h₀,h.q₆]
  · simpa [a,h.p₄] using h₁ 0 4

theorem trimmed [CharZero K] [IsAlgClosed K] {H : Plane K}
    (h : Branch P Q H z 48 2 3 36 12 4 1 12 3 9) :
    ∃ T S : Plane K, Trim T S := by
  obtain ⟨_,_,f⟩ := frame h
  obtain ⟨_,_,g⟩ := f.initial
  obtain ⟨_,_,u⟩ := g.fixed
  obtain ⟨V,hv⟩ := u.trim
  exact ⟨_,V,hv⟩

end J2.OneFortyFour

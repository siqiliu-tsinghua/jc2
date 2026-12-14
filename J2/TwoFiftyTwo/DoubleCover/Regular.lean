module

public import J2.TwoFiftyTwo.DoubleCover.Frame

/-! # The initial constraints from undoing the displacement of the vertical coordinate -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open MvPolynomial OneNinetySix

variable {K : Type*} [Field K] {P Q H N T : Plane K} {a b c d t D E J k : K}

theorem shiftJet (P : Plane K) (c d : K) :
    ∃ R, subst (x K) (undo c d) P = P-C d*(x K^2*pderiv 1 P)+x K^3*R := by
  induction P using MvPolynomial.induction_on with
  | C t => exact ⟨0,by simp⟩
  | add U V hu hv =>
    obtain ⟨R,hR⟩ := hu
    obtain ⟨S,hS⟩ := hv
    exact ⟨R+S,by rw [map_add,hR,hS,map_add];ring⟩
  | mul_X U i ih =>
    obtain ⟨R,hR⟩ := ih
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · refine ⟨R*x K,?_⟩
      rw [map_mul,hR,pderiv_mul,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
      rw [show X (R := K) (0:Fin 2) = x K from rfl,subst_x]
      ring
    · refine ⟨R*undo c d-C c*U+C d*pderiv 1 U*(C c*x K^2+C d*x K),?_⟩
      rw [map_mul,hR,pderiv_mul,pderiv_X_self,show X (R := K) (1:Fin 2) = y K from rfl,subst_y]
      unfold undo
      ring

theorem early (P : Plane K) (c d : K) {i : ℕ} (hi : i < 2) (j : ℕ) :
    entry (subst (x K) (undo c d) P) i j = entry P i j := by
  obtain ⟨R,hR⟩ := shiftJet P c d
  rw [hR,entry_add,entry_sub,entry_scale,entry_x_pow_mul hi,entry_x_pow_mul (by omega),
    mul_zero,sub_zero,add_zero]

theorem second (P : Plane K) (c d : K) :
    entry (subst (x K) (undo c d) P) 2 0 = entry P 2 0-d*entry P 0 1 := by
  obtain ⟨R,hR⟩ := shiftJet P c d
  rw [hR,entry_add,entry_sub,entry_scale,entry_x_pow_mul (by decide : 2 < 3),
    show entry (x K^2*pderiv 1 P) 2 0 = _ from Residue.entry_pad _ 0 0 2,entry_dy]
  simp

theorem regular {m i j : ℕ} (h : Shape P m c d) (hl : i+4*j < m) :
    entry (subst (x K) (undo c d) P) i j = 0 := by
  by_contra hn
  have ht := h.reg _ (mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at ht
  omega

structure Regular (H N T : Plane K) (d : K) : Prop where
  low : entry N 0 0 = 0
  next : entry N 1 0 = 0
  square : (entry H 2 0-d*entry H 0 1)^2 + (entry N 2 0-d*entry N 0 1) = 0
  mixed : 6*entry H 0 1*(entry H 2 0-d*entry H 0 1)^2 +
    3*(entry H 0 1*(entry N 2 0-d*entry N 0 1)+(entry H 2 0-d*entry H 0 1)*entry N 0 1)
    +entry T 0 1 = 0

theorem low_square (h₀ : entry H 0 0 = 0) (h₁ : entry H 1 0 = 0)
    (hp : P = H^2+x K^2*N+C k*x K^6)
    (hr : ∀ i < 6, entry P i 0 = 0) :
    entry N 0 0 = 0 ∧ entry N 1 0 = 0 ∧ entry H 2 0^2+entry N 2 0 = 0 := by
  have he (j : ℕ) (hj : j ≤ 2) : entry (H*H) (j+2) 0 + entry N j 0 = 0 := by
    have ht := hr (j+2) (by omega)
    rw [hp,sq,entry_add,entry_add,entry_scale,entry_x,Residue.entry_pad,
      ite_eq_right (by omega),mul_zero,add_zero] at ht
    exact ht
  refine ⟨?_,?_,?_⟩
  · simpa [entry_mul,Finset.sum_range_succ,h₀,h₁] using he 0 (by decide)
  · simpa [entry_mul,Finset.sum_range_succ,h₀,h₁] using he 1 (by decide)
  · simpa [entry_mul,Finset.sum_range_succ,h₀,h₁,sq] using he 2 (by decide)

set_option maxHeartbeats 600000 in
theorem low_cube (h₀ : entry H 0 0 = 0) (h₁ : entry H 1 0 = 0)
    (n₀ : entry N 0 0 = 0) (n₁ : entry N 1 0 = 0)
    (hq : 2*Q = 2*H^3+3*H*(x K^2*N)+x K^4*T) (hr : entry Q 4 1 = 0) :
    6*entry H 0 1*entry H 2 0^2+
    3*(entry H 0 1*entry N 2 0+entry H 2 0*entry N 0 1)+entry T 0 1 = 0 := by
  have he := congrArg (fun W => entry W 4 1) hq
  rw [show 3*H*(x K^2*N) = 3*(x K^2*(H*N)) by ring,
    ← map_ofNat (C : K →+* Plane K) (n := 2),← map_ofNat (C : K →+* Plane K) (n := 3),
    entry_scale,hr,entry_add,entry_add,entry_scale,entry_scale,
    show entry (x K^2*(H*N)) 4 1 = _ from Residue.entry_pad _ 2 1 2,
    show entry (x K^4*T) 4 1 = _ from Residue.entry_pad _ 0 1 4,
    show H^3 = (H*H)*H by ring] at he
  norm_num [entry_mul,Finset.sum_range_succ,h₀,h₁,n₀,n₁] at he
  linear_combination -he

theorem Frame.regular (g : Frame H N T c d t D E J) : Regular H N T d := by
  obtain ⟨P,Q,k,h,hp,hq⟩ := g.pair
  let φ := subst (x K) (undo c d)
  have h₀ : entry (φ H) 0 0 = 0 := (early H c d (by decide : 0 < 2) _).trans g.h.zero
  have h₁ : entry (φ H) 1 0 = 0 := (early H c d (by decide : 1 < 2) _).trans g.h.short
  have he := congrArg φ hp
  have hf := congrArg φ hq
  simp only [φ,map_mul,map_add,map_pow,map_ofNat,subst_C,subst_x] at he hf
  obtain ⟨n₀,n₁,hs⟩ := low_square h₀ h₁ he (fun i hi => DoubleCover.regular h.left (by omega))
  have hm := low_cube h₀ h₁ n₀ n₁ hf (DoubleCover.regular h.right (by decide))
  simp only [φ,early _ _ _ (by decide : 0 < 2),early _ _ _ (by decide : 1 < 2),second] at n₀ n₁ hs hm
  exact ⟨n₀,n₁,hs,hm⟩

end J2.TwoFiftyTwo.DoubleCover

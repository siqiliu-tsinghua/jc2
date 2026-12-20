module

public import J2.SeventeenLink.Euler
import J2.OneFifty.Endgame

/-! # Total degree bounds from two conjugate exterior positions -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial Residue Poles SeventeenLink

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

private theorem at_root {d : ℤ} (h : Bound (inward 16 3) (translateY f W) d)
    (hn : border W ≠ 0) (hf : f.eval 0 = w) :
    -d ≤ 16*((border W).rootMultiplicity w : ℤ) := by
  have he : border (translateY f W) = (border W).comp (X+C w) := by
    simp [translateY,border_subst,border_along,hf]
  have hh : border (translateY f W) ≠ 0 := by
    rw [he]
    exact mt comp_X_add_C_eq_zero_iff.mp hn
  have ht := coeff_natTrailingDegree_ne_zero.mpr hh
  rw [border_coeff] at ht
  have hs := h _ (MvPolynomial.mem_support_iff.mpr ht)
  rw [wt_inward,idx_left,idx_right,Nat.cast_zero,mul_zero,he] at hs
  rw [rootMultiplicity_eq_natTrailingDegree]
  omega

/-- Each exterior branch imposes a lower bound on the order of the
remaining column after removal of a power of X. -/
theorem width (hw : w ≠ 0) (hv : v ≠ 0) (hd : w ≠ v)
    (hf : f.eval 0 = w) (hg : g.eval 0 = v) (h : Bound (dir 1 1) W (n:ℤ))
    (hl : Bound (inward 1 1) W (-(l:ℤ)))
    (ht : Bound (inward 16 3) (translateY f W) (-(m:ℤ)))
    (hu : Bound (inward 16 3) (translateY g W) (-(m:ℤ)))
    (hk : 16*n+6*k < 2*m+16*l+6) : x K^k ∣ W := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨A,rfl⟩ := ih (by omega)
    have he : border A = 0 := by
      by_contra ha
      have h₀ := Bound.unpad_dir hl
      have h₁ := h.unpad_dir
      rw [translateY,map_mul,map_pow,subst_x] at ht hu
      have ht' := at_root (Bound.unpad_dir ht) ha hf
      have hu' := at_root (Bound.unpad_dir hu) ha hg
      have hn := leadingCoeff_ne_zero.mpr ha
      rw [← coeff_natDegree,border_coeff] at hn
      have hD := h₁ _ (MvPolynomial.mem_support_iff.mpr hn)
      rw [wt_dir,idx_left,idx_right,Nat.cast_zero,zero_mul] at hD
      have hp := coeff_natTrailingDegree_ne_zero.mpr ha
      rw [border_coeff] at hp
      have hL := h₀ _ (MvPolynomial.mem_support_iff.mpr hp)
      rw [wt_dir,idx_left,idx_right,Nat.cast_zero,zero_mul] at hL
      have ho := three_orders ha hw hd (Ne.symm hv)
      rw [show (border A).rootMultiplicity 0 = (border A).natTrailingDegree by
        rw [rootMultiplicity_eq_natTrailingDegree]; simp] at ho
      omega
    obtain ⟨B,rfl⟩ := x_dvd he
    exact ⟨B,by rw [pow_succ,mul_assoc]⟩

theorem window (hw : w ≠ 0) (hv : v ≠ 0) (hd : w ≠ v)
    (hf : f.eval 0 = w) (hg : g.eval 0 = v) (h : Bound (dir 1 1) W (n:ℤ))
    (ht : Bound (inward 16 3) (translateY f W) (-(m:ℤ)))
    (hu : Bound (inward 16 3) (translateY g W) (-(m:ℤ)))
    (hz : zoom 1 1 W = x K^l*P) (hp : x K^i ∣ P)
    (hk : 16*n+6*k < 2*m+16*(l+i)+6) (hj : l+i = k+j) :
    (coeffX P i).natDegree ≤ j := by
  have hl : x K^(l+i) ∣ zoom 1 1 W := by
    rw [hz,pow_add]
    exact mul_dvd_mul_left _ hp
  obtain ⟨S,hs⟩ := width hw hv hd hf hg h (deep_of_zoom hl) ht hu hk
  rw [← coeffX_pad P l i,← hz,hs,map_mul,map_pow,
    show zoom 1 1 (x K) = x K by simp [zoom],hj,coeffX_pad]
  exact zoom_degree _ _

end J2.SeventeenPair

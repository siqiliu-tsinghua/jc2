module

public import J2.Axis378.Source

/-! # A vector field with prescribed divergence and vanishing resonant coefficient -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

variable {D : Plane K}

def θ (P : Plane K) := x K*pderiv 0 P

theorem entry_step (P : Plane K) (i j : ℕ) : entry (x K*P) (i+1) j = entry P i j := by
  rw [← along_X,← slice_coeff,slice_along_mul,Polynomial.coeff_X_mul,slice_coeff]

theorem entry_base (P : Plane K) (j : ℕ) : entry (x K*P) 0 j = 0 := by
  simpa using entry_x_pow_mul (by decide : 0 < 1) P j

theorem entry_θ (P : Plane K) (i j : ℕ) : entry (θ P) i j = i*entry P i j := by
  cases i with
  | zero => simp [θ,entry_base]
  | succ i => rw [θ,entry_step,entry_dx,Nat.cast_succ,mul_comm]

theorem Fits.θ' {p : Mask} (h : Fits P p) : Fits (θ P) p := by
  intro i j he
  rw [entry_θ] at he
  exact h _ _ (right_ne_zero_of_mul he)

structure Flow (F U V D : Plane K) : Prop where
  boundU : Bound (dir 3 1) U 39
  boundV : Bound (dir 3 1) V 40
  top : entry U 5 24 = 0
  pin : entry U 4 19 = 0
  div : θ U+pderiv 1 V = C (40:K)*D
  act : θ F*U+pderiv 1 F*V = C (16:K)*(F*D)

theorem Flow.divergence (h : Flow F U V D) (i j : ℕ) :
    i*entry U i j+(j+1:K)*entry V i (j+1) = 40*entry D i j := by
  have he := congrArg (fun P => entry P i j) h.div
  simp only [entry_add,entry_θ,entry_dy,entry_scale] at he
  rw [mul_comm (entry V i (j+1))] at he
  exact he

variable [CharZero K]

theorem first_multiple (h : Shape F 2 10 16) : entry (F*pderiv 1 F) 4 19 ≠ 0 := by
  rw [h.fits.product h.fits.dy' 4 19 [(2,10)] (by decide +kernel)]
  norm_num [entry_dy,h.high]

theorem Model.field (h : Model F G R J) : ∃ U V, Flow F U V (x K*jac F G) := by
  let W := C (16:K)*(F*pderiv 1 G) - C (24:K)*(G*pderiv 1 F)
  let σ := -(entry W 4 19/entry (F*pderiv 1 F) 4 19)
  let U := W + C σ*(F*pderiv 1 F)
  let V := x K*(C (24:K)*(G*pderiv 0 F) - C (16:K)*(F*pderiv 0 G) - C σ*(F*pderiv 0 F))
  have hf := h.first.weight
  have hg := h.second.weight
  refine ⟨U,V,?_,?_,?_,?_,?_,?_⟩
  · exact (((hf.mul (hg.partial 1)).C_mul 16).sub ((hg.mul (hf.partial 1)).C_mul 24)).add
      (((hf.mul (hf.partial 1)).C_mul σ).mono (by decide))
  · exact (bound_x K _).mul ((((hg.mul (hf.partial 0)).C_mul 24).sub
      ((hf.mul (hg.partial 0)).C_mul 16)).sub (((hf.mul (hf.partial 0)).C_mul σ).mono (by decide)))
  · have hF := h.first.fits
    have hG := h.second.fits
    rw [show U = W + C σ*(F*pderiv 1 F) from rfl,entry_add,entry_scale,
      hF.product hF.dy' 5 24 [] (by decide +kernel),show W = C (16:K)*(F*pderiv 1 G) - C (24:K)*(G*pderiv 1 F) from rfl,
      entry_sub,entry_scale,entry_scale,hF.product hG.dy' 5 24 [(2,10)] (by decide +kernel),
      hG.product hF.dy' 5 24 [(3,15)] (by decide +kernel)]
    norm_num [entry_dy]
    ring
  · unfold U σ
    rw [entry_add,entry_scale,neg_mul,
      div_mul_cancel₀ _ (first_multiple h.first),add_neg_cancel]
  · simp only [U,V,W,θ,jac,map_add,map_sub,pderiv_C,pderiv_mul,
      pderiv_comm 1 0 F,pderiv_comm 1 0 G,show pderiv 1 (x K) = 0 by simp [x]]
    simp only [map_ofNat]
    ring
  simp only [U,V,W,θ,jac,map_ofNat]
  ring

end J2.Axis378

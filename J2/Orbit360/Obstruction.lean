module

public import J2.Orbit360.Coverage

/-! # The degree-four obstruction after radial elimination -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Check

namespace Board
variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F D : K[X]}
    {J z p e : K} {σ : ℕ → K} {f g : Grid}
    {i j k l m n r s : ℕ}

open Packed

def scalarJ (z : K) := 4*z^2+17*z^3

def obstruction (z a b c d u v w : K) :=
  w +
  d*(2+13*z+11*z^2+12*z^3) +
  u^2*(14+13*z+3*z^2+4*z^3) +
  a*v*(12+5*z+6*z^2) +
  b*u*(9+18*z+5*z^2+7*z^3) +
  a*c*(15+8*z+6*z^2+17*z^3) +
  b^2*(7+7*z+8*z^2+18*z^3) +
  a^2*u*(4+5*z+11*z^3) +
  a^2*b*(14+13*z+z^2+17*z^3) +
  a^4*(10+12*z+5*z^2+2*z^3)

def residualCodes : Codes := [
    (ui 4 3,1),
    (fi 4,3191618),
    ((ui 2 3)^2,1061710),
    (fi 1*ui 3 3,24908),
    (fi 2*ui 2 3,1856649),
    (fi 1*fi 3,4481551),
    ((fi 2)^2,4751815),
    ((fi 1)^2*ui 2 3,2883908),
    ((fi 1)^2*fi 2,4461390),
    ((fi 1)^4,545546)]

theorem jac_read (h : Knows σ key stage24) : value σ jac = scalarJ (value σ key) := by
  have hx : (jac,[(1,4472832)]) ∈ stage24 := by decide +kernel
  have he : Check.eval σ (unpack key [(1,4472832)]) = value σ jac := h _ hx
  rw [← he,unpack_cons,show digits key 64 4472832 = Horner.encode key [0,0,4,17]
    by decide +kernel,value_one,Horner.encode_eval,show Check.eval σ (unpack key []) = 0 by rfl]
  norm_num [Horner.val,scalarJ]
  ring

set_option maxHeartbeats 800000 in
theorem residual_read (h : Knows σ key stage24) :
    obstruction (value σ key) (value σ (fi 1)) (value σ (fi 2)) (value σ (fi 3))
        (value σ (fi 4)) (value σ (ui 2 3)) (value σ (ui 3 3)) (value σ (ui 4 3)) = 0 := by
  have hx : (0,residualCodes) ∈ stage24 := by decide +kernel
  have he : Check.eval σ (unpack key residualCodes) = value σ 0 := h _ hx
  simp only [residualCodes,unpack_cons,value_mul,value_pow,
    show Check.eval σ (unpack key []) = 0 by rfl,show value σ 0 = 0 by simp [value],
    show digits key 64 1 = Horner.encode key [1] by decide +kernel,
    show digits key 64 3191618 = Horner.encode key [2,13,11,12] by decide +kernel,
    show digits key 64 1061710 = Horner.encode key [14,13,3,4] by decide +kernel,
    show digits key 64 24908 = Horner.encode key [12,5,6] by decide +kernel,
    show digits key 64 1856649 = Horner.encode key [9,18,5,7] by decide +kernel,
    show digits key 64 4481551 = Horner.encode key [15,8,6,17] by decide +kernel,
    show digits key 64 4751815 = Horner.encode key [7,7,8,18] by decide +kernel,
    show digits key 64 2883908 = Horner.encode key [4,5,0,11] by decide +kernel,
    show digits key 64 4461390 = Horner.encode key [14,13,1,17] by decide +kernel,
    show digits key 64 545546 = Horner.encode key [10,12,5,2] by decide +kernel,Horner.encode_eval] at he
  norm_num [Horner.val] at he
  unfold obstruction
  linear_combination he

theorem unscale {δ a b c d u v w : K} (hδ : δ ≠ 0)
    (h : obstruction z (a*δ^1) (b*δ^2) (c*δ^3) (d*δ^4) (u*δ^2) (v*δ^3) (w*δ^4) = 0) :
    obstruction z a b c d u v w = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 hδ)
  unfold obstruction at *
  linear_combination h

open Good IsLocalRing
variable {O : ValuationSubring K} {δ : ResidueField O} {τ : ℕ → ResidueField O}

theorem Reduced.read [CharP (ResidueField O) 19] (h : Reduced O F U J δ τ)
    {B : Polynomial (ResidueField O)} {m : ℕ → ResidueField O}
    (hb : RedPoly O F B)
    (hm : ∀ i, 2 ≤ i → i ≤ 4 → Red O (entry U i 3) (m i)) :
    ∃ z, Orbit360.angle z = 0 ∧ Red O J (scalarJ z) ∧
      obstruction z (B.coeff 1) (B.coeff 2) (B.coeff 3) (B.coeff 4) (m 2) (m 3) (m 4) = 0 := by
  have hk := solve h.solution h.angle
  have hj := h.jac
  rw [jac_read hk] at hj
  refine ⟨_,h.angle,hj,unscale (h.nonzero fun i hl hr => (hm i hl hr).mem) ?_⟩
  have hf (n) (hn : n ≤ 4) : value τ (fi n) = B.coeff n*δ^n := by
    obtain ⟨_,ht,he⟩ := h.base n hn
    rw [he,ht.unique (hb.coeff n)]
  rw [← hf 1 (by decide),← hf 2 (by decide),← hf 3 (by decide),← hf 4 (by decide),
    ← h.first 2 (by decide) _ (hm 2 (by decide) (by decide)),
    ← h.first 3 (by decide) _ (hm 3 (by decide) (by decide)),
    ← h.first 4 (by decide) _ (hm 4 (by decide) (by decide))]
  exact residual_read hk

end Board

end J2.Orbit360

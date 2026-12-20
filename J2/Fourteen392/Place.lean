module

public import J2.Fourteen392.Positions
public import J2.Check.Modular

/-! # 两个四重根之间的位置递推 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial

variable {K : Type*} [Field K] {L D : K[X]} {κ : K}

def layer (L D : K[X]) (t : K) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), (t+3*i-2*↑(n-i:ℕ))*L.coeff i*D.coeff (n-i)

theorem coeff_layer (L D : K[X]) (t : K) (n : ℕ) :
    (C t*(L*D)+3*(X*derivative L*D)-2*(L*(X*derivative D))).coeff n = layer L D t n := by
  have hx (V : K[X]) (n : ℕ) : (X*derivative V).coeff n = n*V.coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul,coeff_derivative,mul_comm]; simp
  have hc (V W : K[X]) : (V*W).coeff n =
      ∑ i ∈ Finset.range (n+1), V.coeff i*W.coeff (n-i) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => V.coeff i*W.coeff j)]
  rw [coeff_sub,coeff_add,coeff_C_mul,coeff_ofNat_mul,coeff_ofNat_mul,hc L D,hc _ D,hc L _]
  simp only [hx,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem paired_layer (h : pairedForm L D = C κ) (n : ℕ) :
    layer L D 36 n - layer L D 18 (n+1) = 0 := by
  rw [← coeff_layer,← coeff_layer,← coeff_X_mul,← coeff_sub]
  have he : X*(C 36*(L*D)+3*(X*derivative L*D)-2*(L*(X*derivative D))) -
      (C 18*(L*D)+3*(X*derivative L*D)-2*(L*(X*derivative D))) = pairedForm L D := by
    simp only [pairedForm,map_ofNat]
    ring
  rw [he,h]
  simp

namespace Place
open Check

variable [CharP K 29] {σ : ℕ → K} {ps : List Check.Sum} {g : Check.Sum} {r : Combo}

theorem step (h : Zeroes σ ps) (hc : modProof 29 ps (0,0,g) r = true) :
    Zeroes σ (g::ps) := h.cons (h.modProof hc)

end Place

end J2.Fourteen392

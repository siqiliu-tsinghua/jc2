module

public import J2.FourHundred.FifteenThreeLimits
import J2.Local.Change
import J2.Double.Normalize

/-! # Exchanging variables and making both polynomials monic -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

/-- In new variables this is the polynomial X^m R(Y/X²,X). -/
def exchange (m : ℕ) (R : Plane K) := reindex (dir 2 (-1)) ↑m 0 R

theorem Limits.sector (h : Limits R m) :
    Bound (dir 1 3) (exchange m R) ((↑(2*m:ℕ):ℤ)*3) := by
  intro d hd
  obtain ⟨s,hs,rfl⟩ := reindex_hit hd
  have ht := h.total s hs
  have hv := h.inverse s hs
  rw [wt_dir] at ht hv
  rw [wt_dir,idx_left,idx_right,wt_dir]
  omega

theorem Limits.vertex (h : Limits R m) : (border (exchange m R)).coeff (2*m) ≠ 0 := by
  rw [border_coeff,exchange,R.as_sum,map_sum,MvPolynomial.coeff_sum,
    Finset.sum_eq_single_of_mem _ h.sharp]
  · rw [reindex_monomial,MvPolynomial.coeff_monomial,wt_dir,idx_left,idx_right,
      ite_eq_left (by rw [idx_eq_iff]; constructor <;> omega)]
    exact MvPolynomial.mem_support_iff.mp h.sharp
  intro t ht hn
  have he := h.inverse t ht
  rw [wt_dir] at he
  rw [reindex_monomial,MvPolynomial.coeff_monomial,ite_eq_right]
  intro e
  rw [wt_dir,idx_eq_iff] at e
  apply hn
  exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)

theorem Limits.monic (h : Limits R m) :
    ∃ a : K, a ≠ 0 ∧ MonicY (MvPolynomial.C a*exchange m R) (2*m) := by
  refine ⟨_,inv_ne_zero h.vertex,?_,?_⟩
  · apply Bound.C_mul
    intro d hd
    have he := h.sector d hd
    rw [wt_dir] at he
    rw [wt_axis]
    omega
  · rw [slice_scale,h.sector.slice_corner,← map_mul,inv_mul_cancel₀ h.vertex,map_one]

theorem exchanged (h : Limits R 3) (k : Limits S 5)
    (hj : jac R S = MvPolynomial.C J*parameter g) :
    localJac 3 5 (exchange 3 R) (exchange 5 S) =
      MvPolynomial.C J * reindex (dir 2 (-1)) 6 0 (y K*parameter g) := by
  have he := h.inverse.reindex_bracket k.inverse 0 0 0
  rw [zero_add,zero_add] at he
  have ht : weightedEuler (dir 2 (-1)) R * MvPolynomial.pderiv 0 S -
      MvPolynomial.pderiv 0 R * weightedEuler (dir 2 (-1)) S = y K*jac R S := by
    simp [weightedEuler,dir,jac]; ring
  simp only [Int.cast_zero,zero_mul,zero_add,ht,hj] at he
  rw [mul_left_comm,reindex_C_mul] at he
  exact he

def quartic (g : K[X]) (V : Plane K) :=
  V^4+MvPolynomial.C (g.coeff 3)*x K*V^3+MvPolynomial.C (g.coeff 2)*x K^3*V^2+
    MvPolynomial.C (g.coeff 1)*x K^5*V+MvPolynomial.C (g.coeff 0)*x K^7

theorem four_terms (h : g.natDegree ≤ 3) :
    g = C (g.coeff 0)+C (g.coeff 1)*X+C (g.coeff 2)*X^2+C (g.coeff 3)*X^3 := by
  simpa [Finset.sum_range_succ] using g.as_sum_range_C_mul_X_pow' (n:=4) (by omega)

theorem reindex_parameter (h : g.natDegree ≤ 3) :
    reindex (dir 2 (-1)) 6 0 (y K*parameter g) = quartic g (y K) := by
  have term (c : K) (i j : ℕ) :
      reindex (dir 2 (-1)) 6 0 (MvPolynomial.C c*(x K^i*y K^j)) =
      MvPolynomial.C c*(x K^(6-(2*(i:ℤ)-j)).toNat*y K^i) := by
    have he := reindex_term (dir 2 (-1)) 6 0 (idx i j) c
    rw [monomial_pair,idx_left,idx_right,wt_dir,idx_left,idx_right,mul_comm _ (2:ℤ),mul_neg_one,← sub_eq_add_neg] at he
    exact he
  have ha : y K*parameter g = MvPolynomial.C (g.coeff 0)*(x K^0*y K^1)+
      MvPolynomial.C (g.coeff 1)*(x K^1*y K^1)+MvPolynomial.C (g.coeff 2)*(x K^2*y K^1)+
      MvPolynomial.C (g.coeff 3)*(x K^3*y K^1)+MvPolynomial.C 1*(x K^4*y K^2) := by
    conv_lhs => rw [parameter,four_terms h]
    simp only [map_add,map_mul,along_C,along_X,map_pow,map_one]
    ring
  rw [ha,map_add,map_add,map_add,map_add,term,term,term,term,term]
  norm_num [quartic]
  ring

theorem Frame.exchange_pair {w : K[X]} (h : Frame P Q f w J) (a : Inverse f g L)
    (hr : Reversed P R 3 g) (hs : Reversed Q S 5 g) :
    ∃ u v κ : K, κ ≠ 0 ∧ MonicY (MvPolynomial.C u*exchange 3 R) 6 ∧
      MonicY (MvPolynomial.C v*exchange 5 S) 10 ∧
      localJac 3 5 (MvPolynomial.C u*exchange 3 R) (MvPolynomial.C v*exchange 5 S) =
        MvPolynomial.C κ * quartic g (y K) := by
  have h₁ := h.first.limits a hr
  have h₂ := h.second.limits a hs
  obtain ⟨u,hu,hp⟩ := h₁.monic
  obtain ⟨v,hv,hq⟩ := h₂.monic
  refine ⟨u,v,u*v*J,mul_ne_zero (mul_ne_zero hu hv) h.nonzero,hp,hq,?_⟩
  rw [localJac_scale,exchanged h₁ h₂ (h.reversed_jac hr hs),reindex_parameter a.small,
    ← mul_assoc,← map_mul]

end J2.FourHundred.FifteenThree

module

public import J2.Seven.Factor

/-!
# Exclusion of the sevenfold root

The degree-one case forces the derivative relation at the zero of a.
This contradicts the inhomogeneous equation of order 17.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Seven

variable {K : Type*} [Field K] {P Q H : Plane K} {α J κ γ c z : K}
  {a G q m p r s b l d : Polynomial K}

theorem derivative_at_root [CharZero K] (hd : a.natDegree = 1) (hz : a.eval γ = 0)
    (hv : a ∣ G+3*lin α*C κ) (hm : (derivative (prod α κ G)).eval γ = 0) :
    3*(γ-α)*(derivative (derivative (a*G))).eval γ +
      10*(derivative (a*G)).eval γ = 0 := by
  have hg := eval_eq_zero_of_dvd_of_eval_eq_zero hv hz
  have he := derivative_of_natDegree_zero (p := derivative a)
    (by rw [natDegree_derivative,hd])
  simp only [prod,lin,derivative_mul,map_sub,derivative_X,derivative_C,eval_mul,eval_sub,eval_X,
    eval_add,eval_one,eval_ofNat,eval_C,eval_zero] at hg hm
  rw [derivative_mul,map_add,derivative_mul,derivative_mul,he]
  simp only [eval_add,eval_mul,eval_zero,hz]
  linear_combination 6*(derivative a).eval γ*hm + 4*(derivative a).eval γ*hg

variable [CharZero K] [IsAlgClosed K]

theorem Equations.impossible (h : Equations (lin α) p m r s a b l d (C c*X^4) q)
    (ha : α ≠ 0) (hj : J ≠ 0) (he : clock α q = C J) : False := by
  obtain ⟨G,W,k,rfl,hd,hk,hw⟩ := h.eliminate (X_sub_C_ne_zero _)
  obtain ⟨κ,hκ,rfl⟩ := det_constant hj he hd hk
  have hg : G.eval α ≠ 0 := by
    intro h₀
    exact (clock_simple hj he (γ := α) (by rw [eval_mul,h₀,mul_zero])).1 rfl
  obtain ⟨ν,U,hν,hu⟩ := factor hκ hw hg
  obtain ⟨hl,hv⟩ := degree_one hκ hg (clock_degree ha hj he) hν hu
  have hn : a ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hl; contradiction
  obtain ⟨γ,hγ⟩ := IsAlgClosed.exists_root a (by rw [degree_eq_natDegree hn,hl]; decide)
  have hz := IsRoot.def.mp hγ
  exact clock_obstruction ha hj he (by rw [eval_mul,hz,zero_mul]) (derivative_at_root hl hz hd (hv γ hz))

theorem Frame.impossible (h : Frame P Q α J) : False := by
  obtain ⟨_,_,_,_,_,_,hs,hm,he⟩ := h.moments
  exact (hs.equations hm).impossible h.an h.jn he

theorem exclude28_seven (h : Branch P Q H z 36 2 3 28 8 4 1 4 3 7) : False := by
  have hz := h.col_zero
  obtain ⟨_,_,_,_,_,h'⟩ := Double.strip h (γ := 5) rfl (by decide) (by omega)
  obtain ⟨_,_,_,hh⟩ := frame h'
  exact hh.impossible

end J2.Seven

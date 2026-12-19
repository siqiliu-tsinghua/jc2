module

public import J2.Eleven372.Local
public import J2.Eleven372.Moments

/-! # The fourth moments in the common affine coordinate -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

open IsLocalRing Good

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H T U V W : Plane K} {z w a b J u L v t : K} {f g M F A B G : K[X]}
    {i j k d n : ℕ}

namespace Pair
variable (h : Pair P Q f J a b)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem left_site :
    ∃ g, Local (center 0 P) (center 0 Q) (f.comp (X+C 0)) g J ∧
      g.eval 0 = -b ∧ g.coeff 1 = 11*b-a+1 := by
  let g := (X-1)^11 * light a b
  have he : g.eval 0 = -b := by simp [g,light,base];ring
  refine ⟨g,⟨h.translate 0,by simpa using h.zero,?_,he.trans_ne (neg_ne_zero.mpr h.nz)⟩,
    he,?_⟩
  · rw [h.factor,map_zero,add_zero,comp_X]
    unfold g base
    ring
  rw [show g.coeff 1 = (derivative g).eval 0 by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative];simp]
  norm_num [g,light,base,derivative_mul,derivative_pow]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem right_site :
    ∃ g, Local (center 1 P) (center 1 Q) (f.comp (X+C 1)) g J ∧
      g.eval 0 = a+b ∧ g.coeff 1 = 11*(a+b)+a+1 := by
  let g := (X+1)^11 * ((light a b).comp (X+1))
  have he : g.eval 0 = a+b := by simp [g,light,base]
  refine ⟨g,⟨h.translate 1,?_,?_,he.trans_ne h.unit⟩,he,?_⟩
  · rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,h.one]
  · rw [h.factor,map_one,mul_comp,pow_comp,base,sub_comp,pow_comp,X_comp]
    unfold g
    ring
  rw [show g.coeff 1 = (derivative g).eval 0 by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative];simp]
  norm_num [g,light,base,derivative_mul,derivative_pow,derivative_comp,eval_comp]
  ring

variable (D : ValuationSubring K) [CharP (ResidueField D) 19]

theorem third (hr : Piece P Q T R 72 40) (he : entry R 3 71 = 0) :
    ∃ m n : ResidueField D, (m = 3 ∨ m = -1) ∧ (n = 3 ∨ n = -1) ∧
      ∃ v : K, Red D (v^19*(-b)^2/(J/19)^3) m ∧
        Red D ((-v)^19*(a+b)^2/(J/19)^3) n := by
  obtain ⟨g,hg,hg',_⟩ := h.left_site
  obtain ⟨l,hl,hl',_⟩ := h.right_site
  obtain ⟨v,h₁,h₂⟩ := h.unweighted hr he
  obtain ⟨m,hm,hv⟩ := hg.third D h₁
  obtain ⟨n,hn,hw⟩ := hl.third D h₂
  rw [hg'] at hv
  rw [hl'] at hw
  exact ⟨m,n,hm,hn,v,hv,hw⟩

theorem fourth (hp : Vanishing P (y K^3*(y K-1)^3*Q)) :
    ∃ v w₀ w₁ : K, Red D (w₀^19*(-b)^9/(J/19)^4) (-3) ∧
      Red D (w₁^19*(a+b)^9/(J/19)^4) (-3) ∧
      2*(-b)*v = (5*b-a+1)*w₀ ∧ 2*(a+b)*(-v) = -(5*(a+b)+a+1)*w₁ := by
  obtain ⟨g,hg,hg',hg''⟩ := h.left_site
  obtain ⟨l,hl,hl',hl''⟩ := h.right_site
  obtain ⟨v,h₁,h₂⟩ := h.weighted hp
  obtain ⟨w₀,hw₀,he₀⟩ := hg.fourth D h₁
  obtain ⟨w₁,hw₁,he₁⟩ := hl.fourth D h₂
  rw [hg'] at hw₀
  rw [hl'] at hw₁
  rw [hg',hg''] at he₀
  rw [hl',hl''] at he₁
  refine ⟨v,w₀,w₁,hw₀,hw₁,?_,?_⟩
  · linear_combination he₀
  linear_combination he₁

end Pair

end J2.Eleven372

module

public import J2.Small360.Match

/-! # Comparing all the endpoint clocks at the critical ratio -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {P Q W U V : Plane K}
    {f g j p q l : K[X]} {a b c d E F A B D G L H T : ℤ} {u v z : K}
    {n r k m i : ℕ}
variable [CharZero K] [IsAlgClosed K]

namespace Ray
variable (h : Ray P E c f)
include h

theorem one_clock (s : Stage P E c f Q F B D) (t : h.Follows Q F D)
    (hc : 5*h.d = 2*h.A) (hs : 5*(E+B-D) = 2*E)
    (he : f^3*s.g^5 = C u*s.j^5) :
    ∃ S, Clock h.d.toNat h.A.toNat h.p S (-(h.b:K)) ∧
      S.leadingCoeff^5 = u*h.p.leadingCoeff^2 := by
  obtain ⟨H,q,k⟩ := layer_exists h.a h.b F (translate s.other h.shift).top.nonzero
  obtain ⟨_,hq,dg,_⟩ := h.allowance s t k
  obtain ⟨Z,l,j,w,r⟩ := h.observe t
  have hd : 3*h.A+5*H = 5*Z := by
    apply mul_left_cancel₀ h.ep.ne'
    linear_combination h.A*hs + 5*hq - 5*w
  have hz : Z = h.A+H-h.d := by omega
  have hh := h.row.bracket k
  rw [show h.A+H+h.a = Z+h.a+h.d by omega,j.row,
    ← map_intCast (Polynomial.C : K →+* K[X])] at hh
  have hj := j.ne h.bp
  have hq' := k.ne h.bp
  have hp := h.row.ne h.bp
  obtain ⟨S,hS,hw⟩ := clock_of_stop hp hq' hj h.pos h.dp (Int.cast_ne_zero.mpr h.bp.ne')
    (by rw [← hz]; exact r) hh
  have jl := rebase j (E+F-c)
  unfold pull at jl
  rw [localJac_subst_y,h.unit,mul_one,
    show Z+h.a+h.d+h.b*(E+F-c-(E+F)) = Z by rw [h.clock];ring] at jl
  have j₀ := rebase s.jac (E+F-c)
  rw [show D+c+1*(E+F-c-(E+F)) = D by ring] at j₀
  have hm := h.match_leads s.first s.other j₀ k jl (h.height' hq dg)
    (h.height' w (r.degrees h.pos hp hj h.degree)) (by omega) hd he
  have h₀ := congrArg leadingCoeff hS
  rw [leadingCoeff_mul,leadingCoeff_mul] at h₀
  refine ⟨S,hw,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 5 (leadingCoeff_ne_zero.mpr hj))
  rw [← mul_pow,← h₀,mul_pow]
  linear_combination h.p.leadingCoeff^2*hm

theorem shared (ht : h.Final) (hc : 5*h.d = 2*h.A) :
    ∃ u : K, u ≠ 0 ∧ ∀ t : Ray P E c f, 5*t.d = 2*t.A →
      ∃ S, Clock t.d.toNat t.A.toNat t.p S (-(t.b:K)) ∧
        S.leadingCoeff^5 = u*t.p.leadingCoeff^2 := by
  obtain ⟨Q,F,B,D,⟨s⟩,he,all⟩ := ht
  have hs : 5*(E+B-D) = 2*E := by
    apply mul_left_cancel₀ h.pos.ne'
    linear_combination E*hc - 5*he
  obtain ⟨u,hu,h₀⟩ := h.central s hs he
  refine ⟨u,hu,fun t h' => t.one_clock s (all t ?_) h' hs h₀⟩
  apply le_of_mul_le_mul_left _ (by decide : (0:ℤ) < 5)
  linear_combination h.A*h' - t.A*hc

end Ray

end J2.Small360

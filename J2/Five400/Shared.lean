module

public import J2.Five400.Source
public import J2.Residue.Terminal

/-! # A common sign for the five terminal shapes -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


open FourClusters (atCurve atCurve_border)
open MvPolynomial (pderiv)
open GD (Agree)

variable {M : Plane K → K[X]}


variable {o : Fin 5 → Point K} {b₀ : Point K}
    {ζ μ η : Fin 5 → K[X]} {ξ : Fin 5 → K}

open CommonRow
variable {Φ : ℕ → Plane K → Plane K → Plane K} {h : K}

/-- Read the coefficient at the common vertex first on the parent,
then by the source equation in the child. -/
theorem Scene.gap (s₀ : Scene P Q R f l J)
    (he : CommonRow.Expansion 3 4 Φ) (ht : First (Φ 20 P Q) 125 g)
    (hl : Law 20 (3*4*20) 127 f 125 g) (hz : f.rootMultiplicity z = 4)
    (hd : Fork P Q z u J w (w-d)) :
    5*d^2*amplitude g 23 z = J*u^5 := by
  obtain ⟨H,t,hc,sp,p,hp⟩ := quartic s₀.data.toFace s₀.common hz
  rw [unit_order (sp.col_ne t.bp)] at hp
  obtain ⟨A,hA,ha,hw⟩ := he.split_at (j := 100) (l := 23) ht hl (by decide) hz
    .refl (s₀.data.toFace.chart hz (by decide)) t hc sp (p := p)
    (by rw [hp]; decide) (by rw [hp]; decide) rfl rfl
  have hn : C u * stem w (w-d) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hd.un)
      (((monic_X_sub_C w).pow 3).mul (monic_X_sub_C (w-d))).ne_zero
  have eq := source_equation he hn hd.first hd.second s₀.data.jn hd.jac hA
  have hs := separation hd.sep hd.un rfl ha eq
  rw [hw,sub_sub_cancel] at hs
  linear_combination hs / 4

namespace Fitted

variable (s₀ : Fitted P Q R G f l J M o)
include s₀

theorem mother : f = (border G)^4 := by
  have hm := s₀.quintic.monic
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le s₀.data.monic (hm.border_monic.pow 4)
  · apply GD.dvd_of_orders s₀.data.monic.ne_zero
    intro z
    by_cases hz : 0 < f.rootMultiplicity z
    · have hz' := (root_mem s₀.data.monic.ne_zero).mpr hz
      rw [s₀.toScene.order hz',order_pow hm.border_monic.ne_zero]
      obtain ⟨i,rfl⟩ := (s₀.roots z).mp hz'
      have := (rootMultiplicity_pos hm.border_monic.ne_zero).mpr
        (show IsRoot (border G) (o i).z from s₀.border_zero i)
      omega
    omega
  rw [natDegree_pow,hm.border_degree,s₀.data.degree]

theorem common_row (ht : g ≠ 0) (hl : Law 20 (3*4*20) 127 f 125 g) :
    g = C g.leadingCoeff * (border G)^23 := by
  have hm := s₀.quintic.monic
  have hu : unitLeading g = (border G)^23 := by
    apply eq_of_monic_of_dvd_of_natDegree_le (hm.border_monic.pow _) (unit_monic ht)
    · apply GD.dvd_of_orders (hm.border_monic.pow _).ne_zero
      intro z
      have he := hl.orders (by decide) z
      rw [s₀.mother,order_pow hm.border_monic.ne_zero] at he
      rw [unit_order ht,order_pow hm.border_monic.ne_zero]
      omega
    have he := hl.degree
    rw [s₀.data.degree] at he
    rw [unit_degree ht,natDegree_pow,hm.border_degree]
    omega
  rw [← hu,unitLeading,mul_comm g,← mul_assoc,← map_mul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr ht),map_one,one_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem slope_at (i : Fin 5) :
    (derivative (border G)).eval (o i).z * (weights o i).eval 0 =
      mass (centres o) (weights o) := by
  have he := (s₀.quintic.slope i).coeff (i := 0) (by decide)
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_C,eval_mul,
    atCurve_border,border_dy] at he
  simpa only [centres,(s₀.sites i).t.root] using he

end Fitted

omit [CharZero K] [IsAlgClosed K] in
theorem powers_at (hs : D.eval z = 0) (hf : f = D^4) (hg : g = C c * D^23) :
    amplitude f 4 z = ((derivative D).eval z)^4 ∧
    amplitude g 23 z = c*((derivative D).eval z)^23 := by
  obtain ⟨A,ha⟩ := dvd_iff_isRoot.mpr (show IsRoot D z from hs)
  have hm : (derivative D).eval z = A.eval z := by
    rw [ha,derivative_mul]
    simp
  have h₁ : f = (X-C z)^4*A^4 := by rw [hf,ha,mul_pow]
  have h₂ : g = (X-C z)^23*(C c*A^23) := by rw [hg,ha,mul_pow]; ring
  rw [amplitude_factor h₁,amplitude_factor h₂,hm,eval_mul,eval_C,eval_pow,eval_pow]
  exact ⟨rfl,rfl⟩

omit [IsAlgClosed K] in
private theorem same_code (hδ : d ≠ 0) (hx : t ≠ 0)
    (hg : 5*d^2*(c*t^23) = J*(t^4)^5)
    (hs : J = -4*(3*h+3)*(4*h+8/3)*(t^4*d)^2*v^5)
    (hh : 6*h^2 = 1) (hm : t*v = u) :
    (40+80*h)*u^5 = -5*c := by
  rw [← hm]
  apply mul_left_cancel₀ (show d^2*t^23 ≠ 0 by positivity)
  linear_combination hg + t^20*hs - 8*d^2*t^28*v^5*hh

/-- The leading coefficient of the same common row determines the sign at
every site. The moment in the denominator is nonzero. -/
theorem Fitted.shared (s₀ : Fitted P Q R G f l J M o) :
    ∃ h, ∀ i, Balance (o i).U (o i).V (weights o i) (amplitude f 4 (o i).z*(o i).d) h J := by
  obtain ⟨Φ,g,he,ht,hl⟩ := s₀.common.witness
  have hg := s₀.common_row ht.ne hl
  have hn := s₀.family.mass_ne
  choose r hr using s₀.balance
  have code (i : Fin 5) :
      (40+80*r i)*(mass (centres o) (weights o))^5 = -5*g.leadingCoeff := by
    have hz := (s₀.roots (o i).z).mpr ⟨i,rfl⟩
    have hf := (s₀.sites i).t
    have hδ := s₀.toScene.gap he ht hl (s₀.toScene.order hz) hf.fork
    obtain ⟨h₁,h₂⟩ := powers_at (s₀.border_zero i) s₀.mother hg
    have hs := (hr i).source
    rw [h₁,h₂] at hδ
    rw [h₁] at hs
    exact same_code hf.dn (mul_ne_zero_iff.mp ((s₀.slope_at i).trans_ne hn)).1
      hδ hs (hr i).root (s₀.slope_at i)
  refine ⟨r 0,fun i => ?_⟩
  have hq : r 0 = r i := by
    have h₁ := mul_right_cancel₀ (pow_ne_zero _ hn) ((code 0).trans (code i).symm)
    linear_combination h₁ / 80
  rw [hq]
  exact hr i

end J2.Five400

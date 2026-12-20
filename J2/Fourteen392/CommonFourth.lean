module

public import J2.Fourteen392.First
public import J2.Orbit360.Window

/-! # 两个四重根共用的第四项 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction
variable {u : Finset K}

open Orbit360

omit [CharZero K] [IsAlgClosed K] in
theorem Twin.fixQ (h : Twin P Q f J u) (c : K) : Twin P (Orbit360.fixQ 2 c P Q) f J u := by
  refine ⟨⟨fix_face h.toFace c,h.width,?_,h.orders,h.single,?_⟩,h.toFourSites⟩
  · exact h.widthQ.sub (((((bound_x K (dir (-1) 1)).pow 2).mul h.width).C_mul c).mono (by decide))
  intro i hi
  obtain ⟨B,R,hp,he⟩ := h.direct i hi
  refine ⟨B,R,?_,he⟩
  convert hp.sub_multiple (y K^i*MvPolynomial.C c*x K^2) using 1
  rw [Orbit360.fixQ]
  ring

structure Normal (P Q : Plane K) (f : K[X]) (J : K) (u : Finset K) (c : K) : Prop
    extends Twin P Q f J u where
  gap : x K^4 ∣ Q^3-P^4
  fourth : coeffX (Q^3-P^4) 4 = C c*f^10

omit [IsAlgClosed K] in
theorem Twin.normal (h : Twin P Q f J u) : ∃ V c, Normal P V f J u c := by
  obtain ⟨z,hz⟩ := h.single
  have hd : 0 < f.natDegree := by rw [h.degree]; decide
  obtain ⟨a,U,hU⟩ := angle_fix h.first h.second hz hd h.equation
  have hh := h.fixQ a
  have hr := difference_order h.first h.monic.ne_zero hh.equation hU (by decide)
  have hn : border U = 0 := by
    by_contra he
    have := hr.orders (by decide) h.monic.ne_zero he hd z
    rw [hz] at this
    omega
  obtain ⟨V,hV⟩ := x_dvd hn
  have he : (Orbit360.fixQ 2 a P Q)^3-P^4 = x K^4*V := by rw [hU,hV,← mul_assoc,← pow_succ]
  have hv := difference_order h.first h.monic.ne_zero hh.equation he (by decide)
  have ht : RowRel 2 20 f (f^10) := by
    unfold RowRel
    norm_num [derivative_pow,map_ofNat]
    ring
  obtain ⟨c,hc⟩ : ∃ c, border V = C c*f^10 := by
    by_cases hw : border V = 0
    · exact ⟨0,by simp [hw]⟩
    obtain ⟨c,_,hc⟩ := hv.unique ht (by decide) h.monic.ne_zero hw (pow_ne_zero _ h.monic.ne_zero)
    exact ⟨c,hc⟩
  refine ⟨_,c,hh,⟨V,he⟩,?_⟩
  rw [he,coeffX_pad V 4 0,coeffX_zero,hc]

end J2.Fourteen392

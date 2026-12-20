module

public import J2.Fourteen392.FourSites
public import J2.Poles.Rescale

/-! # 把两个四重根同时正规化到 0 和 1 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction
variable {u : Finset K}

structure Twin (P Q : Plane K) (f : K[X]) (J : K) (u : Finset K) : Prop extends
    Twelve P Q f J, FourSites f 1 u

omit [CharZero K] [IsAlgClosed K] in
theorem Twelve.scale (h : Twelve P Q f J) (hb : b ≠ 0) (ht : t ≠ 0) :
    ∃ j, Twelve (dilate t b (b^36)⁻¹ P) (dilate t b (b^48)⁻¹ Q) (scaled b 12 f) j := by
  obtain ⟨j,hj⟩ := h.rescale_xy hb ht
  refine ⟨j,hj,h.width.dilate _ _ _,h.widthQ.dilate _ _ _,?_,?_,?_⟩
  · intro z
    rw [scaled_order_at hb h.monic.ne_zero]
    exact h.orders _
  · obtain ⟨z,hz⟩ := h.single
    exact ⟨z/b,by rw [scaled_order_at hb h.monic.ne_zero,mul_div_cancel₀ _ hb,hz]⟩
  intro i hi
  obtain ⟨B,R,hp,he⟩ := h.direct i hi
  have hc := hp.scale t hb (inv_ne_zero (pow_ne_zero 36 hb)) ((b^48)⁻¹*(b^i)⁻¹)
  have hy : dilate t b ((b^48)⁻¹*(b^i)⁻¹) (y K^i*Q) = y K^i*dilate t b (b^48)⁻¹ Q := by
    rw [dilate,dilate,map_mul (subst _ _),map_pow,subst_y,mul_pow,← map_pow,map_mul]
    have hu : MvPolynomial.C (b^i)⁻¹ * MvPolynomial.C (b^i) = (1:Plane K) := by
      rw [← map_mul,inv_mul_cancel₀ (pow_ne_zero i hb),map_one]
    linear_combination MvPolynomial.C (b^48)⁻¹*y K^i*(subst (MvPolynomial.C t*x K)
      (MvPolynomial.C b*y K) Q)*hu
  rw [hy] at hc
  exact ⟨_,_,hc,by rw [entry_dilate,he,mul_zero]⟩

theorem Twelve.twin (h : Twelve P Q f J) :
    ∃ U V : Plane K, ∃ L J u, Twin U V L J u := by
  obtain ⟨U,V,L,a,g,h₀,ha,h₁⟩ := h.double
  obtain ⟨j,hs⟩ := g.scale ha one_ne_zero
  obtain ⟨u,hu⟩ := hs.sites_four (by rw [scaled_order_at ha g.monic.ne_zero,mul_zero,h₀])
    one_ne_zero (by rw [scaled_order_at ha g.monic.ne_zero,mul_one,h₁])
  exact ⟨_,_,_,_,_,hs,hu⟩

end J2.Fourteen392

module

public import J2.Wide378.Thirty.Split
public import J2.Poles.Rescale

/-! # Putting the two successive nonzero centers at one

The parent transformation is (x,y) ↦ (t²x,ay), with t z = a.
On the chart of slope 1/2 this gives (x,Y) ↦ (tx,zY). -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q : Plane K} {f g L : Polynomial K}
    {a t z u v w J : K} {n : ℕ}

def childAt (n : ℕ) (c : K) (P : Plane K) :=
  MvPolynomial.C c * focus 1 2 n (center 1 P)

structure Aligned (P Q : Plane K) (g : Polynomial K) (α β J : K) : Prop where
  left : Bound (inward 1 2) (center 1 P) (-60)
  right : Bound (inward 1 2) (center 1 Q) (-90)
  small : α ≠ 0
  large : β ≠ 0
  pair : Pair (childAt 60 α P) (childAt 90 β Q) g 1 J
  orbit : ∃ L, Orbits g L 2 0

private theorem zoom_scale (P : Plane K) (he : t*z = a) (u : K) :
    zoom 1 2 (dilate (t^2) a u P) = dilate t z u (zoom 1 2 P) := by
  subst a
  simp only [zoom,dilate,map_mul,subst_C,subst_subst,subst_x,subst_y,map_pow,pow_one,
    mul_pow]
  rw [mul_mul_mul_comm]

private theorem align_scale (hp : Bound (inward 1 2) (center a P) (-(n:ℤ)))
    (he : t*z = a) (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Bound (inward 1 2) (center 1 (dilate (t^2) a u P)) (-(n:ℤ)) ∧
    ∃ α : K, α ≠ 0 ∧
      dilate t z w (MvPolynomial.C v*focus 1 2 n (center a P)) =
        childAt n α (dilate (t^2) a u P) := by
  have hc : center 1 (dilate (t^2) a u P) = dilate (t^2) a u (center a P) := by
    rw [← scale_center,mul_one]
  have hq := hp.dilate (t^2) a u
  rw [hc]
  let α := w*v/(u*t^n)
  refine ⟨hq,α,div_ne_zero (mul_ne_zero hw hv) (mul_ne_zero hu (pow_ne_zero _ ht)),?_⟩
  have hf := zoom_scale (center a P) he u
  rw [zoom_eq hp,zoom_eq hq,← scale_pad] at hf
  have hg := mul_left_cancel₀ (pow_ne_zero n (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) hf
  rw [Nat.cast_one] at hg
  unfold α
  rw [childAt,hc,focus,focus,Nat.cast_one,one_mul,hg,dilate,dilate,map_mul,subst_C,
    ← mul_assoc,← map_mul,← mul_assoc,← map_mul,div_mul_cancel₀ _ (mul_ne_zero hu (pow_ne_zero n ht))]

private theorem orbit_scale (h : Orbits g L 2 0) (hz : z ≠ 0) :
    ∃ T, Orbits (scaled z 30 g) T 2 0 := by
  refine ⟨C (z^30)⁻¹ * Good.dilate (z^2) L,by decide,?_,?_⟩
  · rw [eval_mul,eval_C,← coeff_zero_eq_eval_zero,Good.coeff_dilate,pow_zero,mul_one,
      coeff_zero_eq_eval_zero]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hz)) h.nz
  rw [scaled,h.split,pow_zero,one_mul,one_mul,map_mul,expand_C,expand_eq_comp_X_pow,
    expand_eq_comp_X_pow]
  change C _ * (L.comp _).comp _ = C _ * (L.comp _).comp _
  rw [comp_assoc,comp_assoc,pow_comp,X_comp,mul_comp,C_comp,X_comp,mul_pow,map_pow]

theorem Pair.rescale (h : Pair P Q g z J) (ht : t ≠ 0) :
    ∃ j, Pair (dilate t z (z^60)⁻¹ P) (dilate t z (z^90)⁻¹ Q) (scaled z 30 g) 1 j := by
  obtain ⟨j,hj⟩ := h.toFace.rescale_xy h.unit ht
  refine ⟨j,hj,one_ne_zero,?_,?_,?_⟩
  · rw [scaled_order_at h.unit h.monic.ne_zero,mul_zero,h.axis]
  · intro v hv
    rw [scaled_order_at h.unit h.monic.ne_zero]
    exact h.roots _ (by rw [mul_pow,hv,one_pow,mul_one])
  intro v hv
  rw [scaled_order_at h.unit h.monic.ne_zero]
  apply h.rest
  rw [mul_pow]
  intro he
  exact hv (mul_left_cancel₀ (pow_ne_zero _ h.unit) (by rw [he,one_pow,mul_one]))

theorem Frame.align [CharZero K] [IsAlgClosed K] (h : Frame P Q f a J) :
    ∃ U V p j g α β k, Frame (K := K) U V p 1 j ∧ Aligned U V g α β k := by
  obtain ⟨H,z,s⟩ := h.resolve
  obtain ⟨α,β,k,hα,hβ,hp⟩ := s.child (h.chart h.root (by decide))
  obtain ⟨L,ho,_⟩ := s.orbit
  let t := a/z
  have ht : t ≠ 0 := div_ne_zero h.unit s.unit
  have he : t*z = a := div_mul_cancel₀ _ s.unit
  obtain ⟨j,hj⟩ := h.toFace.rescale_xy h.unit (pow_ne_zero 2 ht)
  obtain ⟨k',hk⟩ := hp.rescale ht
  have ha (n : ℕ) : (a^n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ h.unit)
  have hz (n : ℕ) : (z^n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ s.unit)
  have h₁ : Bound (inward 1 2) (center a P) (-(60:ℤ)) := by simpa using s.tie.first
  have h₂ : Bound (inward 1 2) (center a Q) (-(90:ℤ)) := by simpa using s.tie.second
  obtain ⟨hu,A,hA,hA'⟩ := align_scale (n := 60) h₁ he ht (ha 72) hα (hz 60)
  obtain ⟨hv,B,hB,hB'⟩ := align_scale (n := 90) h₂ he ht (ha 108) hβ (hz 90)
  rw [hA',hB'] at hk
  refine ⟨_,_,_,j,_,A,B,k',⟨hj,one_ne_zero,?_,?_,h.leftHigh.dilate _ _ _,
    h.rightHigh.dilate _ _ _,h.leftLow.dilate _ _ _,h.rightLow.dilate _ _ _⟩,
    hu,hv,hA,hB,hk,orbit_scale ho s.unit⟩
  · rw [scaled_order_at h.unit h.monic.ne_zero,mul_one,h.root]
  rw [scaled_order_at h.unit h.monic.ne_zero,mul_zero,h.axis]

end J2.Wide378.Thirty

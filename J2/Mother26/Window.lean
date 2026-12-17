module

public import J2.Mother26.Reverse
public import J2.Check.Local
public import J2.DoubleRim.Root

/-! # Two simultaneous width bounds with neither centre on the original axis -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R : Plane K} {f : K[X]} {a b d z J : K}
    {m n E F : ℕ}

private theorem radial_zero (hb : Bound (inward 3 1) P (-(E:ℤ))) (hc : Bound (axis 0) P E) :
    slice (radial E P) 0 = 0 := by
  ext i
  rw [slice_coeff,Check.entry_radial,coeff_zero]
  by_cases hi : entry P i 0 = 0
  · rw [hi,mul_zero]
  have hm := MvPolynomial.mem_support_iff.mpr hi
  have h₁ := hb _ hm
  have h₂ := hc _ hm
  rw [wt_inward,idx_left,idx_right] at h₁
  rw [wt_axis,idx_left] at h₂
  simp [show i = E by omega]

/-- Both radial derivatives would vanish on the original axis. -/
theorem Frame.off_axis (h : Frame P Q f a J)
    (hb : Bound (J2.axis 0) (tilt b P) 32) (hc : Bound (J2.axis 0) (tilt b Q) 48) : b ≠ 0 := by
  rintro rfl
  rw [tilt_zero] at hb hc
  have hh := congrArg (fun U => slice U 0) (show
    localJac (↑(32:ℕ)) (↑(48:ℕ)) P Q = MvPolynomial.C J*x K^78 from h.equation)
  rw [slice_scale] at hh
  simp [localJac,slice_sub,slice_mul,slice_x_pow] at hh
  have h₀ := radial_zero (E := 32) h.leftLow hb
  have h₁ := radial_zero (E := 48) h.rightLow hc
  norm_num at h₀ h₁
  rw [h₀,h₁] at hh
  simp [h.jn] at hh

/-- After shifting the first reverse root to zero, the second is at d.
The original axis is recovered with the shift -b. -/
structure Window (P Q : Plane K) (f : K[X]) (a b d J : K) : Prop
    extends Face 2 3 16 2 32 P Q f J where
  unit : a ≠ 0
  root : f.rootMultiplicity a = 26
  axis : f.rootMultiplicity 0 = 6
  first_ne : b ≠ 0
  second_ne : b+d ≠ 0
  leftRim : Rim 32 P d
  rightRim : Rim 48 Q d
  leftLow : Bound (inward 3 1) (tilt (-b) P) (-32)
  rightLow : Bound (inward 3 1) (tilt (-b) Q) (-48)

variable [CharZero K] [IsAlgClosed K]

theorem Reverse.guide (h : Reverse P Q R f a J) : Guides P 32 Q 48 48 := by
  have g := h.full
  have hf := pow_ne_zero 2 g.monic.ne_zero
  have hu : Tall P 32 2 (f^2) := by
    refine ⟨by decide,by decide,layer_border g.first hf _,not_full_of_order hf (z := a) ?_ ?_,?_⟩
    · rw [order_pow g.monic.ne_zero,h.root]; decide
    · rw [order_pow g.monic.ne_zero,h.root,natDegree_pow,g.degree]; decide
    rw [natDegree_pow,g.degree]; decide
  exact (hu.outer (layer_border g.second (pow_ne_zero _ g.monic.ne_zero) 48)
    g.jn (i := 78) (by decide) g.equation).1

theorem Reverse.rims (h : Reverse P Q R f a J) :
    ∃ b d : K, Rim 32 (tilt b P) d ∧ Rim 48 (tilt b Q) d := by
  rcases h.alternatives with ⟨b,hb⟩|⟨b,c,hn,hb,hc⟩
  · have hv := h.orders.vertex
    have ht := top_of_mem h.high hv (by simp [wt_idx])
    have hy : PureRow (dir 1 1) P 64 b := full_multiplicity (ht.faceCol_ne (by decide))
      (h.high.faceCol_degree hv (by decide) (by decide)) hb
    obtain ⟨hu,hm⟩ := hy.translate h.high (n := 1) (by decide) (by decide)
    have g := h.shift b
    have hp := g.orders.half rfl hu hm
    have hq : tilt b Q ≠ 0 := fun e => (h.full.monic.pow 3).ne_zero
      (by rw [← g.full.second,e,map_zero])
    have hv' := g.guide.double (E := 32) (F := 48) (by decide)
      g.orders.vertex hq (p := 2) (by decide) le_rfl hp
    exact ⟨b,0,rim_same hp,rim_same hv'⟩
  have hp := h.half_width hb
  have hp' := h.half_width hc
  have side (t : K) := (h.shift t).guide.right (by decide) (by decide)
    (h.shift t).orders.vertex (by decide)
  exact ⟨b,c-b,rim_distinct hn hp hp',rim_distinct hn
    (side b hp (h.shift b).full.table.monic.bound)
    (side c hp' (h.shift c).full.table.monic.bound)⟩

theorem Frame.window (h : Frame P Q f a J) :
    ∃ b d : K, Window (tilt b P) (tilt b Q) f a b d J := by
  obtain ⟨R,g⟩ := h.reverse
  obtain ⟨b,d,hp,hq⟩ := g.rims
  have hn := h.off_axis hp.width hq.width
  have hn' : b+d ≠ 0 := by
    rw [add_comm]
    apply h.off_axis
    · rw [← tilt_add]; exact hp.other
    rw [← tilt_add]; exact hq.other
  exact ⟨b,d,(g.shift b).full.toFace,h.unit,h.root,h.axis,hn,hn',hp,hq,
    by simpa [tilt_add] using h.leftLow,by simpa [tilt_add] using h.rightLow⟩

end J2.Mother26

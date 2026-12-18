module

public import J2.WideFourteen.Window

/-! # The sharp moments force a common width of six -/

@[expose] public section
noncomputable section
namespace J2.WideFourteen
open Polynomial Residue Poles
open scoped Classical

open Fourteen Moment
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V A B R W H T G L Z : Plane K} {z b v J : K} {f F : K[X]} {i j m n k : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem angle (h : Trapezoid P 1 12 60) (w : Frame 4 P) :
    Bound (dir 1 6) (Moment.tilt 1 12 60 P) 76 ∧
    angular 4 P = reindex (dir 1 6) 76 1 (Moment.tilt 1 12 60 P) := by
  constructor
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := reindex_hit (P := reindex (axis 0) 12 1 P) hd
    obtain ⟨e,he,rfl⟩ := reindex_hit hv
    have hl := w.low _ he
    have hx := h.left _ he
    have hy := h.right _ he
    rw [wt_axis] at hx
    rw [wt_inward] at hl
    rw [wt_dir] at hy
    rw [wt_dir,idx_left,idx_right,wt_dir,idx_left,idx_right,wt_axis]
    omega
  rw [P.as_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hl := h.left d hd
  have hr := h.right d hd
  rw [wt_axis] at hl
  rw [wt_dir] at hr
  rw [angular_monomial _ _ _ (by omega) (by omega),h.monomial_eq hd,reindex_monomial,
    wt_dir,idx_left,idx_right]
  congr 5
  omega

theorem widen (t : Fourteen.Marked P Q f J)
    (hp : Trapezoid P 1 12 60) (hq : Trapezoid Q 1 15 75)
    (hz : z ≠ 0) (he : border (center z (Moment.tilt 1 12 60 P)) = X^12) :
    Regular P Q f J := by
  have hx : Frame 4 P := ⟨hp.box,t.end_form.1.first⟩
  have hy : Frame 5 Q := ⟨hq.box,t.end_form.1.second⟩
  obtain ⟨Z,hw,w⟩ := quotient t hp hq
  obtain ⟨hR,hS⟩ := tilt_read hp hq hw (by decide) rfl rfl w.div
  obtain ⟨hv,hs⟩ := w.values t hx hy
  let p := slice (Moment.tilt 1 5 26 Z) 1
  have hj : localJac 72 90 (Moment.tilt 1 12 60 P) (Moment.tilt 1 15 75 Q) =
      x K^(72+90-3)*(MvPolynomial.C (-J)*y K) := by
    have h := hp.tilt_eqn hq (j := 1) (i := 25) t.equation (by decide)
    change localJac 72 90 _ _ = MvPolynomial.C (-J)*x K^(72+90-3)*y K^1 at h
    rw [h,pow_one]
    ring
  have hi (hzero : p.coeff 24 = 0) : p = 0 := by
    have hh : entry Z 4 6 = 0 := by
      rwa [show entry Z 4 6 = p.coeff 24 from
        ((slice_coeff ..).trans (hw.read (i := 4) (j := 6) (v := 1) (u := 24) rfl rfl)).symm]
    ext j
    rw [coeff_zero]
    rcases lt_trichotomy j 24 with hl|rfl|hl
    · exact hR.zero_unit (by decide) (hp.top (top t).1) (MomentLimit.power_of_jac_at hj)
        (by decide) (by norm_num; omega)
    · exact hzero
    by_cases h : j = 25
    · subst j
      rw [show p.coeff 25 = entry Z 4 5 from (slice_coeff ..).trans (hw.read (i := 4) (j := 5) (v := 1) (u := 25) rfl rfl)]
      exact hv hh
    exact hw.gap (a := 1) (b := 5) (r := 25) w.deep (i := 4) rfl (by omega)
  have hh : (slice (Moment.tilt 1 5 26 Z) 0).coeff 30 ≠ 0 := by
    rw [slice_coeff,hw.read (i := 5) (j := 1) rfl rfl]
    exact hs
  have ho : (border (Moment.tilt 1 12 60 P)).rootMultiplicity z = 12 := by
    rw [rootMultiplicity_eq_natTrailingDegree,← border_center,he]
    simp
  have hn : border (Moment.tilt 1 15 75 Q) ≠ 0 := by
    have ht := hq.top (top t).2
    rw [slice_border] at ht
    intro h
    rw [h,coeff_zero] at ht
    exact zero_ne_one ht
  obtain ⟨q,hq'⟩ := MomentLimit.regular_at hR hS (hp.top (top t).1) hn
    (by decide) (d := 6) (l := 15) (by decide) rfl rfl hj ho (by simp [t.jn,hz]) (by decide)
    (i := 24) (by decide) hi (j := 30) (by decide) (fun _ => hh)
  obtain ⟨q',h₀,h₁⟩ := truncate_shift (by decide) hq'
  obtain ⟨ha,hb⟩ := angle hp hx
  refine ⟨t,⟨hx,hy⟩,?_⟩
  rw [hb]
  exact ha.swap h₀ h₁

end J2.WideFourteen

module

public import J2.TwoForty.InnerSeven

/-! # The mixed determinant at a sevenfold child of a ninefold root -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q A B U V : Plane K}
  {a b d e f : Polynomial K} {J : K}

namespace InnerSeven

theorem determinant (hu : (slice U 9).eval 0 = 1) (hv : (slice V 15).eval 0 = 1)
    (hj : Order V U 60 36 3)
    (hb : Mark V (U^2) 15 b) (ha : Mark V (y K*U^2) 15 a)
    (hd : Mark U V 9 d) (he : Mark U (y K*V) 9 e)
    (h₁ : ∀ j, 16 < j → b.coeff j = 0) (h₂ : ∀ j, 28 < j → d.coeff j = 0) :
    b.coeff 15 = 0 ∧
      (b.coeff 16 ≠ 0 → b.coeff 16*e.coeff 31 = a.coeff 19*d.coeff 28) := by
  refine ⟨hb.zero_unit (by decide) hv (hj.power 2) (by decide) (by decide),fun hn => ?_⟩
  obtain ⟨G,hv',hw⟩ := hb.locate (by decide) hv (hj.power 2) (by decide) hn (by decide)
    (by decide : 0 < 4) (by decide)
  have hb' := hb.shift (by decide) G
  have ha' := hb.next ha (by decide) G
  rw [map_pow] at hb' ha'
  have hw' := hb'.companion (by decide) hv' (hj.map (moveY G)) (by decide) (by decide)
    (by decide : 0 < 4) rfl hw
  have hu' := pure_border (hd.shift (by decide) G).height
    (by rw [move,hd.height.slice_moveY,hu]) (by decide : 0 < 4) hw'
  have hw₂ : Bound (inward (↑(4:ℕ)) 1) (move G U^2) (-(↑(72:ℕ):ℤ)) :=
    (hw'.pow 2).mono (by decide)
  obtain ⟨h₃,h₄⟩ := hb'.rows ha' (by decide) hv' (by decide : 0 < 4) hw hw₂
    (by decide : 16+4*(15-1) ≤ 72)
  obtain ⟨h₅,h₆⟩ := (hd.shift (by decide) G).rows (hd.next he (by decide) G)
    (by decide) hu' (by decide : 0 < 4) hw' (r := 60) hw (by decide : 28+4*(9-1) ≤ 60)
  have h₇ := Moment.row_coeff h₃ h₁ h₄ (by decide : 3 < 4)
  have h₈ := Moment.row_coeff h₅ h₂ h₆ (by decide : 3 < 4)
  change a.coeff 19+G.coeff 3*b.coeff 16 = 0 at h₇
  change e.coeff 31+G.coeff 3*d.coeff 28 = 0 at h₈
  linear_combination b.coeff 16*h₈-d.coeff 28*h₇

theorem impossible (h : InnerSeven P Q f J)
    (hp : Bound (axis 0) P 9) (hq : Bound (axis 0) Q 15) : False := by
  have p : Trapezoid P 1 9 27 := ⟨hp,h.hp⟩
  have q : Trapezoid Q 1 15 45 := ⟨hq,h.hq⟩
  obtain ⟨A,B,w,ha,hb,_⟩ := h.quotients
  have hj : Order (Moment.tilt 1 15 45 Q) (Moment.tilt 1 9 27 P) 60 36 3 := by
    refine ⟨-(MvPolynomial.C (-J)*y K),?_⟩
    change localJac 60 36 _ _ = x K^93 * _
    have hh := p.tilt_eqn q h.equation (j := 1) (by decide)
    change localJac 36 60 _ _ = MvPolynomial.C (-J)*x K^93*y K^1 at hh
    rw [pow_one] at hh
    unfold localJac at hh ⊢
    linear_combination -hh
  have hA := w.divA
  rw [pow_two] at hA
  have hh := tilt_read q (p.mul p) ha (by decide) rfl rfl hA
  rw [p.tilt_mul p,← pow_two] at hh
  obtain ⟨hd,he⟩ := tilt_read p q hb (by decide) rfl rfl w.divB
  have hm := determinant (p.top h.top.1) (q.top h.top.2) hj hh.1 hh.2 hd he
    (fun j hj => ha.gap (a := 2) (b := 5) (r := 26) w.wa (i := 4) rfl (by omega))
    (fun j hj => hb.gap (a := 2) (b := 5) (r := 40) w.wb (i := 7) rfl (by omega))
  simp only [slice_coeff,ha.read (show 4+1=5 from rfl) (show 4+15=15+1*4 from rfl),
    ha.read (show 4+1=5 from rfl) (show 3+16=15+1*4 from rfl),
    ha.read (show 5+0=5 from rfl) (show 1+19=15+1*5 from rfl),
    hb.read (show 7+1=8 from rfl) (show 3+28=24+1*7 from rfl),
    hb.read (show 8+0=8 from rfl) (show 1+31=24+1*8 from rfl)] at hm
  obtain ⟨u,v,σ,t,b⟩ := h.angular w
  apply b.impossible
  refine t.moments b hm.1 (hm.2 ?_)
  intro he
  exact b.firstMoment (by rw [t.a.read 4 3 (by decide) (by decide),he,mul_zero])

end InnerSeven

end J2.TwoForty

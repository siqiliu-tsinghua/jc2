module

public import J2.Eightfold.Frame

/-! # Uniqueness of the first two layers of a cubic clock -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Mother

variable {K : Type*} [Field K] [CharZero K] {F L W U V : K[X]}

def jetSlope (F U : K[X]) : K[X] :=
  5*derivative F*U+X*(2*derivative (derivative F)*U+3*derivative F*derivative U)

/-- Initial data needed before taking the linear part of the clock. -/
structure Jets (F U V : K[X]) : Prop where
  value : F ∣ U*X^3-1
  first : F ∣ jetSlope F U
  clock : F^2 ∣ clockOp F U V-13

namespace Frame

theorem simple (h : Frame F L W) {z : K} (hz : F.eval z = 0) :
    (derivative F).eval z ≠ 0 ∧ L.eval z ≠ 0 ∧ z ≠ 0 := by
  have he := congrArg (eval z) h.clock
  have hv := h.value z hz
  refine ⟨fun hh => ?_,fun hh => ?_,fun hh => ?_⟩
  · norm_num [clockOp,hz,hh] at he
  · simp [hh] at hv
  · simp [hh] at hv

theorem coprime (h : Frame F L W) : IsCoprime F (derivative F) := by
  have he := h.clock
  unfold clockOp at he
  have ha : (13:K) ≠ 0 := by norm_num
  have ht := congrArg (C : K →+* K[X]) (inv_mul_cancel₀ ha)
  rw [map_mul,map_ofNat,map_one] at ht
  refine ⟨C ((13:K)⁻¹)*(-derivative L*W-3*L*derivative W),L*W,?_⟩
  linear_combination C ((13:K)⁻¹)*he + (1-derivative F*L*W)*ht

theorem divides [IsAlgClosed K] (h : Frame F L W)
    (he : ∀ z, F.eval z = 0 → U.eval z = 0) : F ∣ U := by
  have hn : F ≠ 0 := by
    intro hz
    have := h.simple (z:=0) (by simp [hz])
    exact this.2.2 rfl
  exact (h.coprime.dvd_of_dvd_mul_left (GD.rad_log hn)).trans (GD.rad_dvd hn he)

theorem twice [IsAlgClosed K] (h : Frame F L W)
    (he : ∀ z, F.eval z = 0 → U.eval z = 0 ∧ (derivative U).eval z = 0) :
    F^2 ∣ U := by
  obtain ⟨D,hD⟩ := h.divides (U:=U) fun z hz => (he z hz).1
  rw [sq,hD]
  apply mul_dvd_mul_left
  apply h.divides
  intro z hz
  have ht := (he z hz).2
  rw [hD] at ht
  exact (mul_eq_zero.mp (show (derivative F).eval z*D.eval z = 0 by
    simpa [hz] using ht)).resolve_left (h.simple hz).1

omit [CharZero K] in
private theorem vanishing {z : K} (hz : F.eval z = 0) (hd : F ∣ U) : U.eval z = 0 := by
  obtain ⟨G,rfl⟩ := hd
  simp [hz]

theorem agree (h : Frame F L W) (j : Jets F U V) {z : K} (hz : F.eval z = 0) :
    L.eval z = U.eval z ∧ (derivative L).eval z = (derivative U).eval z := by
  have he := vanishing hz j.value
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_one,sub_eq_zero] at he
  obtain ⟨hp,_,hn⟩ := h.simple hz
  have hv := mul_right_cancel₀ (pow_ne_zero 3 hn) ((h.value z hz).trans he.symm)
  refine ⟨hv,?_⟩
  have hf := vanishing hz j.first
  simp only [jetSlope,eval_add,eval_mul,eval_ofNat,eval_X] at hf
  have ht := h.slope z hz
  rw [hv] at ht
  apply mul_left_cancel₀ (mul_ne_zero hn (mul_ne_zero (show (3:K) ≠ 0 by norm_num) hp))
  linear_combination ht-hf

theorem initial [IsAlgClosed K] (h : Frame F L W) (j : Jets F U V) :
    F^2 ∣ L-U ∧ F^2 ∣ W-V := by
  constructor
  · apply h.twice
    intro z hz
    obtain ⟨hv,hd⟩ := h.agree j hz
    simp [hv,hd]
  apply h.twice
  intro z hz
  obtain ⟨hp,hl,_⟩ := h.simple hz
  obtain ⟨hv,hd⟩ := h.agree j hz
  obtain ⟨D,hD⟩ := j.clock
  rw [← h.clock] at hD
  have h₀ := congrArg (eval z) hD
  simp [clockOp,hz,← hv] at h₀
  have hw : V.eval z = W.eval z := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (13:K) ≠ 0 by norm_num) hp) hl)
    linear_combination h₀
  have h₁ := congrArg (fun p => (derivative p).eval z) hD
  simp [clockOp,hz,← hv,← hd,hw,derivative_pow] at h₁
  have hw' : (derivative V).eval z = (derivative W).eval z := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (10:K) ≠ 0 by norm_num) hp) hl)
    linear_combination h₁
  simp [hw,hw']

end Frame

end J2.Eightfold

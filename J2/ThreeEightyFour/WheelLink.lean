module

public import J2.ThreeEightyFour.WheelInner
import J2.FivePair.Move
import J2.Split360.Horizon

/-! # The first displacement and the ninth coefficient after translation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

def core (z : K) := X^15*quartic (z^4)^8

def next (z a s u : K) := C s+C u*X^4+C a*(18*X^2*quartic (z^4)+36*X^6)

omit [IsAlgClosed K] in
theorem core_order (hz : z ≠ 0) : (core z).rootMultiplicity z = 8 := by
  have hh : (quartic (z^4)).rootMultiplicity z = 1 := by
    apply simple_order (by simp [quartic])
    simp only [quartic,map_sub,derivative_C]
    norm_num [derivative_X_pow,hz]
  rw [core,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (quartic_ne _))),rootMultiplicity_eq_zero
      (show ¬ (X^15).IsRoot z by simpa [IsRoot] using hz),order_pow (quartic_ne _),hh]

omit [IsAlgClosed K] in
theorem core_read (hz : z ≠ 0) :
    ∃ m : K, m ≠ 0 ∧ ∀ H : K[X],
      ((core z*H).comp (X+C z)).coeff 8 = m*H.eval z ∧
      (H.eval z = 0 → ((core z*H).comp (X+C z)).coeff 9 = m*(derivative H).eval z) := by
  obtain ⟨G,hG,hg⟩ := order_factor
    (show core z ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (quartic_ne _))) z
  rw [core_order hz] at hG
  refine ⟨_,hg,fun H => ?_⟩
  rw [hG,mul_assoc,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have he := coeff_X_pow_mul ((G*H).comp (X+C z)) 8 0
  rw [zero_add] at he
  constructor
  · rw [he,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add,eval_mul]
  intro hh
  have ht := coeff_X_pow_mul ((G*H).comp (X+C z)) 8 1
  have hv (F : K[X]) : F.coeff 1 = (derivative F).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative];simp
  rw [show 9 = 1+8 by decide,ht,hv,derivative_comp,derivative_mul]
  simp [hh]

omit [CharZero K] [IsAlgClosed K] in
theorem translated {s u : K} (hf : f = X^6*quartic (z^4)^3) (hp : border P = f^3)
    (he : coeffX P 1 = core z*(C s+C u*X^4)) :
    coeffX (move z a P) 1 = (core z*next z a s u).comp (X+C z) := by
  rw [move_one,derivative_comp,derivative_add,derivative_X,derivative_C,add_zero,one_mul,
    ← show (C a).comp (X+C z) = C a from C_comp,← mul_comp,← add_comp]
  congr 1
  rw [he,hp,hf,derivative_pow,derivative_mul,derivative_pow,derivative_pow]
  have hd : derivative (quartic (z^4)) = 4*X^3 := by
    simp only [quartic,map_sub,derivative_C]
    norm_num [derivative_X_pow,map_ofNat]
  rw [hd]
  norm_num [core,next,map_ofNat]
  ring

theorem Stage.link (h : Stage P Q f L J) (hz : z ≠ 0) (hf : f = X^6*quartic (z^4)^3)
    (ht : Tie (move z a P) (move z a Q) 3 4 3 7 4) :
    a ≠ 0 ∧ z*entry (move z a P) 1 9 = 12*a*entry (move z a P) 0 9 := by
  obtain ⟨H,T,hi⟩ := h.inner.2
  obtain ⟨s,u,he⟩ := h.first_row hz ht
  have hm := h.midpoint (pow_ne_zero 4 hz) hf he h.tangent
  obtain ⟨m,h₀,hr⟩ := core_read hz
  have hp := translated (a := a) hf h.first he
  have hh := X_pow_dvd_iff.mp (Split360.orders (i := 1) (l := 9) ht.first (by decide))
    8 (by decide)
  rw [hp,(hr _).1] at hh
  have hw := (mul_eq_zero.mp hh).resolve_left h₀
  have hv := hw
  simp [next,quartic] at hv
  have hu : u+60*a*z^2 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 hz)
    linear_combination (5*hv-hm)/3
  constructor
  · intro hn
    rw [hn] at hu
    simp at hu
    rw [hu] at hm
    have hs : s = 0 := by linear_combination hm/5
    exact hi.nonzero (by simp [he,hu,hs])
  have hb : border P = core z*(X^3*quartic (z^4)) := by rw [h.first,hf,core];ring
  rw [← coeffX_coeff,hp,(hr _).2 hw,← coeffX_coeff,coeffX_zero,
    show move z a P = FivePair.move a (center z P) from rfl,FivePair.move_border,
    border_center,hb,(hr _).2 (by simp [quartic])]
  simp only [next,quartic,derivative_mul,map_add,map_sub,derivative_C]
  norm_num [derivative_X_pow]
  linear_combination 4*m*z^4*hu

end J2.ThreeEightyFour.Wheel

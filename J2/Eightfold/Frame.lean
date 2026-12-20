module

public import J2.Eightfold.InverseSums
public import J2.GD.Radical

/-! # Affine normalization of the cubic clock -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Mother

variable {K : Type*} [Field K] [CharZero K] {F L W E G Y : K[X]}

/-- The clock and the two prescribed jets of the nonic, in the new coordinate. -/
structure Frame (F L W : K[X]) : Prop where
  nine : L.natDegree = 9
  ten : W.natDegree = 10
  clock : clockOp F L W = 13
  value : ∀ z, F.eval z = 0 → L.eval z*z^3 = 1
  slope : ∀ z, F.eval z = 0 →
    5*(derivative F).eval z*L.eval z +
      z*(2*(derivative (derivative F)).eval z*L.eval z +
        3*(derivative F).eval z*(derivative L).eval z) = 0

variable {c k a s j : K}

omit [CharZero K] in
private theorem transport_clock (he : clockOp F L W = C c)
    (hy : derivative Y = C s) (hf : F.comp Y = C a * G)
    (ha : a ≠ 0) {l r : K} (hc : l*r*s*c = 13*a) :
    clockOp G (C l*L.comp Y) (C r*W.comp Y) = 13 := by
  have hp := congrArg (fun p : K[X] => p.comp Y) he
  simp only [clockOp,sub_comp,mul_comp,ofNat_comp,C_comp] at hp
  have ht : clockOp (F.comp Y) (L.comp Y) (W.comp Y) = C s * C c := by
    simp only [clockOp,derivative_comp,hy]
    linear_combination C s*hp
  have hc' := congrArg (C : K →+* K[X]) hc
  rw [hf] at ht
  simp only [clockOp,derivative_mul,derivative_C,map_mul,map_ofNat] at ht hc' ⊢
  apply mul_left_cancel₀ (C_ne_zero.mpr ha)
  linear_combination C l*C r*ht + hc'

theorem normalize (h₁ : L.natDegree = 9) (h₂ : W.natDegree = 10)
    (he : clockOp F L W = C c) (hc : c ≠ 0) (hk : k ≠ 0)
    (hv : ∀ z, F.eval z = 0 → L.eval z*(E.eval z)^3 = k)
    (hd : ∀ z, F.eval z = 0 →
      5*(derivative F).eval z*L.eval z*(derivative E).eval z =
      -(2*(derivative (derivative F)).eval z*L.eval z +
        3*(derivative F).eval z*(derivative L).eval z)*E.eval z)
    (hy : derivative Y = C s) (hY : Y.natDegree = 1) (hs : s ≠ 0)
    (hf : F.comp Y = C a * G) (ha : a ≠ 0)
    (hE : E.comp Y = C j * X) (hj : j ≠ 0) : ∃ U V, Frame G U V := by
  let l := j^3/k
  have hl : l ≠ 0 := div_ne_zero (pow_ne_zero _ hj) hk
  let r := 13*a/(l*s*c)
  have hr : r ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) ha)
    (mul_ne_zero (mul_ne_zero hl hs) hc)
  refine ⟨C l*L.comp Y,C r*W.comp Y,?_,?_,transport_clock he hy hf ha (by
    unfold r; field_simp),?_,?_⟩
  · rw [natDegree_C_mul hl,natDegree_comp,h₁,hY,mul_one]
  · rw [natDegree_C_mul hr,natDegree_comp,h₂,hY,mul_one]
  · intro z hz
    have h₀ : F.eval (Y.eval z) = 0 := by rw [← eval_comp,hf]; simp [hz]
    have h' := hv _ h₀
    have hx := congrArg (eval z) hE
    rw [eval_comp,eval_mul,eval_C,eval_X] at hx
    rw [hx] at h'
    rw [eval_mul,eval_C,eval_comp]
    unfold l; field_simp
    linear_combination h'
  intro z hz
  have h₀ : F.eval (Y.eval z) = 0 := by rw [← eval_comp,hf]; simp [hz]
  have h' := hd _ h₀
  have hp := congrArg (fun p => (derivative p).eval z) hf
  have hq := congrArg (fun p => (derivative (derivative p)).eval z) hf
  have hJ := congrArg (fun p => (derivative p).eval z) hE
  have hj' := congrArg (eval z) hE
  simp [derivative_comp,hy,eval_comp] at hp hq hJ hj' ⊢
  apply mul_left_cancel₀ (mul_ne_zero ha hj)
  linear_combination l*s^2*h' -
    5*l*L.eval (Y.eval z)*(derivative F).eval (Y.eval z)*s*hJ -
    (5*l*j*L.eval (Y.eval z)+3*z*l*j*s*(derivative L).eval (Y.eval z))*hp -
    2*z*l*j*L.eval (Y.eval z)*hq -
    l*s^2*(2*(derivative (derivative F)).eval (Y.eval z)*L.eval (Y.eval z)+
      3*(derivative F).eval (Y.eval z)*(derivative L).eval (Y.eval z))*hj'

end J2.Eightfold

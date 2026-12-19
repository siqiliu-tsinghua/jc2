module

public import J2.ThreeEightyNine.EightCut
public import J2.Eightfold.Scale

/-! # The common normalization of three consecutive polar coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {F L W D : K[X]} {c z : K}

open scoped Classical
open Eightfold Eightfold.Angle

namespace Three

theorem zero_numer (g : Three P Q R T f J p n) (h : Mother f F L W c) :
    numer T F 0 = C (entry (T 2) 3 65) := by
  obtain ⟨_,_,hh⟩ := g.degrees h.cubic h.three
  obtain ⟨hd,he⟩ := hh 0
  rw [mul_zero] at hd
  rw [leadingCoeff,hd,pow_zero,one_mul] at he
  rw [eq_C_of_natDegree_eq_zero hd,he]

theorem scales (g : Three P Q R T f J p n) (h : Mother f F L W c)
    (hz : z ∈ group f 8) :
    let a := (derivative F).eval z
    let u := a^8 * L.eval z
    ∃ l q : K, l ≠ 0 ∧ 9*q^2+51*q+79 = 0 ∧
      3*J = 13*(3*q+8)*u^5*l^13*4^3 ∧
      entry (T 2) 3 65 = a*u*(l^3*4) ∧
      (numer T F 1).eval z = a^4*u*(-(l^4)*4) ∧
      (numer T F 2).eval z = a^7*u*(l^5*4*(-q-4/3)) := by
  obtain ⟨D,hD,he,hd,hl,_⟩ := h.cut hz
  have hf : f = (X-C z)^8*(D^8*L) := by rw [h.prod,hD,mul_pow,mul_assoc]
  have hu : (derivative F).eval z ^ 8 * L.eval z ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (he.symm.trans_ne hd)) hl
  have hh := g.toBoard.toFace
  have hc := hh.chart ((mem_group (by decide : 0 < 8)).mp hz) (by decide)
  have ht := tie hc
  have hform := ht.endForm hc .refl hh.first hh.second (hh.centered z) hf
    (d:=1) (by decide) (by decide) (by decide)
  rw [eval_mul,eval_pow,he] at hform
  obtain ⟨a,b,t,d,e,ha⟩ := Angle.representation hform hu
  obtain ⟨hr,hs⟩ := Octuple.rows hform hu ha
  have hJ : (3:K)*J/1 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) g.jn) one_ne_zero
  obtain ⟨l,q,hln,hq,h₁,_,h₃,h₄,h₅,h₆⟩ := hs.scale (by simpa using hJ)
  have h₀ := Octuple.trace0 hform hu ha hr (g.trace h hz (r:=0) (by decide))
  have hd' := Octuple.trace3 hform hu ha hr (g.trace h hz (r:=1) (by decide))
  have he' := Octuple.trace6 hform hu ha hr (g.trace h hz (r:=2) (by decide))
  refine ⟨l,q,hln,hq,by simpa using h₆,?_,?_,?_⟩
  · simpa [g.zero_numer h,h₃] using h₀
  · rw [hd',h₄]
  · rw [he',h₁,h₄,h₅]
    ring

/-- The same label fixes both the square of the fourth row and the ratio
of the fifth row to that square. -/
theorem polar (g : Three P Q R T f J p n) (h : Mother f F L W c)
    (hz : z ∈ group f 8) :
    let m := entry (T 2) 3 65
    let v := (numer T F 1).eval z
    let w := (numer T F 2).eval z
    v ≠ 0 ∧ 4*L.eval z*v^3 = -m^4 ∧
      ∃ k : K, k^2-3*k+3 = 0 ∧ m*w = k*v^2 ∧
        48*J*v^2 = 13*(4-3*k)*m^7*(derivative F).eval z := by
  obtain ⟨l,q,hl,hq,hJ,hm,hv,hw⟩ := g.scales h hz
  obtain ⟨_,_,he,hd,hL,_⟩ := h.cut hz
  have ha := he.symm.trans_ne hd
  dsimp only
  rw [hm,hv,hw]
  refine ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (mul_ne_zero (pow_ne_zero _ ha) hL))
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hl)) (by norm_num)),by ring,-q-4/3,?_,by ring,?_⟩
  · linear_combination hq/9
  rw [show 48*J = 16*(3*J) by ring,hJ]
  ring

end Three

end J2.ThreeEightyNine.Eights

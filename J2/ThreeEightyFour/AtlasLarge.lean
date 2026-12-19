module

public import J2.ThreeEightyFour.AtlasCeiling

/-! # Ruling out both lower degrees of the first remainder -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] {A D L f U V H : K[X]} {p q m n : ℕ}

namespace Blocks

variable [CharP K p]

theorem base_ne (h : Blocks q A D L f U V H) (hp : 40 < p) (hd : H.natDegree ≤ 1) :
    L.eval 0 ≠ 0 := by
  intro hz
  obtain ⟨hf,hv,hu,_⟩ := h.origin
  simp only [hz,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 4 ≠ 0),neg_zero] at hf hv hu
  have h₁ := congrArg (fun t => (derivative t).eval 0) h.square
  simp [derivative_mul,derivative_pow,hz,hv,hf] at h₁
  have h₂ := congrArg (fun t => (derivative t).eval 0) h.second
  simp [derivative_mul,derivative_pow,hz,hf] at h₂
  have ht : derivative (derivative H) = 0 := by
    have hc : (derivative H).natDegree = 0 := by have := natDegree_derivative_le H; omega
    rw [eq_C_of_natDegree_eq_zero hc,derivative_C]
  have h₃ := congrArg (fun t => (derivative (derivative t)).eval 0) h.next
  simp [ht,derivative_mul,derivative_pow,hv,hf,hu,h₁] at h₃
  have h2 : (2:K) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (Good.natCast_nonzero (K := K) (n := 2) (by decide) (by omega : 2 < p))
  have h8 := pow_ne_zero 3 h2
  rw [show (2:K)^3 = 8 by norm_num] at h8
  have nv : (derivative V).eval 0 ≠ 0 := by
    rw [← h₂,← coeff_zero_eq_eval_zero,coeff_derivative]
    simpa using mul_ne_zero h2 h.sd
  simp [nv,h2,h8] at h₃

theorem large [IsAlgClosed K] (h : Blocks q A D L f U V H) (hp : 40 < p) :
    f.natDegree+1 = q := by
  by_contra hn
  obtain ⟨nv,dv,nu,du⟩ := h.sizes hp
  have hq := h.range
  have df := h.df
  have dh := h.ceiling hp
  have hh : H = C ((L.eval 0)^6) := by
    rw [← h.origin.2.2.2,← coeff_zero_eq_eval_zero]
    exact eq_C_of_natDegree_eq_zero (by omega)
  have hl := h.base_ne hp (by omega)
  obtain ⟨W,hw⟩ := h.divides
  have dl : (V*W).natDegree ≤ 3*U.natDegree := by
    rw [← hw]
    compute_degree; omega
  have dw : W.natDegree = 0 := by
    by_cases nw : W = 0
    · simp [nw]
    rw [natDegree_mul nv nw] at dl
    omega
  let l := L.eval 0
  have hm : W = C (28*l^9) := by
    have he := congrArg (eval 0) hw
    norm_num [h.origin.2.2.2,h.origin.2.2.1,h.origin.2.1] at he
    rw [eq_C_of_natDegree_eq_zero dw,coeff_zero_eq_eval_zero]
    apply congrArg C
    apply mul_left_cancel₀ (pow_ne_zero 3 hl)
    dsimp only [l]
    linear_combination -he
  have h28 : (28:K) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (Good.natCast_nonzero (K := K) (n := 28) (by decide) (by omega : 28 < p))
  rw [hm,natDegree_mul nv (C_ne_zero.mpr (mul_ne_zero h28 (pow_ne_zero 9 hl))),
    natDegree_C] at dl
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root U (degree_ne_of_natDegree_ne (show U.natDegree ≠ 0 by omega))
  rw [IsRoot.def] at hr
  have hx := congrArg (eval r) hw
  have hy := congrArg (eval r) h.next
  rw [hm,hh] at hx
  rw [hh] at hy
  norm_num [hr] at hx hy
  have h8 := Good.natCast_nonzero (K := K) (n := 8) (by decide) (by omega : 8 < p)
  have h9 := Good.natCast_nonzero (K := K) (n := 9) (by decide) (by omega : 9 < p)
  have h11 := Good.natCast_nonzero (K := K) (n := 11) (by decide) (by omega : 11 < p)
  push_cast at h8 h9 h11
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero h8 h9) h11) (pow_ne_zero 24 hl)
  dsimp only [l] at hx
  linear_combination 8*((L.eval 0)^12 + V.eval r * (28*(L.eval 0)^9))*hx +
    (28*(L.eval 0)^9)^2*hy

end Blocks

end J2.ThreeEightyFour.Atlas

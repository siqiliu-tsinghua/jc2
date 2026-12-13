module

public import J2.GD.Orders

/-!
# Separating the integer and fractional multiplicities

Writing f^m = J^n B avoids adjoining any radicals. The multiplicity in J
is the integer part of μ r, the multiplicity in B is n times its
fractional part.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {f J B N D : Polynomial K} {m n : ℕ} {c : K}

structure Parts (n : ℕ) (A J B : Polynomial K) : Prop where
  den : 0 < n
  int_ne : J ≠ 0
  frac_ne : B ≠ 0
  split : A = J^n * B
  small : ∀ z : K, B.rootMultiplicity z < n

theorem parts (hf : f ≠ 0) (hn : 0 < n) :
    ∃ J B : Polynomial K, Parts n f J B := by
  induction h : f.natDegree using Nat.strong_induction_on generalizing f with
  | h k ih =>
    by_cases hl : ∀ z : K, f.rootMultiplicity z < n
    · exact ⟨1,f,hn,one_ne_zero,hf,by simp,hl⟩
    push Not at hl
    obtain ⟨z,hz⟩ := hl
    obtain ⟨g,hg⟩ := (pow_dvd_pow (X-C z) hz).trans (pow_rootMultiplicity_dvd f z)
    have hnz : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hf : (X-C z)^n*g ≠ 0)
    rw [hg,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) hnz,natDegree_pow,
      natDegree_X_sub_C,mul_one] at h
    obtain ⟨J,B,hp⟩ := ih _ (show g.natDegree < k by omega) hnz rfl
    exact ⟨(X-C z)*J,B,hn,mul_ne_zero (X_sub_C_ne_zero _) hp.int_ne,hp.frac_ne,
      by rw [hg,hp.split,mul_pow,mul_assoc],hp.small⟩

namespace Parts

theorem order (h : Parts n (f^m) J B) (hf : f ≠ 0) (z : K) :
    m*f.rootMultiplicity z = n*J.rootMultiplicity z+B.rootMultiplicity z := by
  have he := congrArg (rootMultiplicity z) h.split
  rwa [order_pow hf,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ h.int_ne) h.frac_ne),
    order_pow h.int_ne] at he

theorem floor (h : Parts n (f^m) J B) (hf : f ≠ 0) (z : K) :
    J.rootMultiplicity z = m*f.rootMultiplicity z / n := by
  rw [h.order hf]
  symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  · rw [Nat.add_mul,one_mul,Nat.mul_comm (J.rootMultiplicity z)]
    exact Nat.add_lt_add_left (h.small z) _

theorem residue (h : Parts n (f^m) J B) (hf : f ≠ 0) (z : K) :
    B.rootMultiplicity z = (m*f.rootMultiplicity z) % n := by
  have he := h.order hf z
  rw [h.floor hf] at he
  have := Nat.mod_add_div (m*f.rootMultiplicity z) n
  omega

theorem multiple [IsAlgClosed K] [CharZero K] (h : Parts n (f^m) J B)
    (e : Negative m n f N D c) (hr : IsRelPrime N D) : D ∣ J := by
  apply dvd_of_orders e.denom
  intro z
  by_cases hz : 0 < D.rootMultiplicity z
  · rw [h.floor e.nz,(e.pole hr hz).2,Nat.mul_div_cancel_left _ h.den]
  · omega

end Parts
end J2.GD

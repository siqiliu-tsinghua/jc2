module

public import J2.ThreeEightyNine.Jet.Determine

/-! # Cyclic readings fix the residue modulo the square of the cubic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother

variable {K : Type*} [Field K] {a b c d e t y z w δ m : K}
    {F L W U V D : K[X]}

def cubic (a b c : K) := (X-C a)*(X-C b)*(X-C c)
def grad (a b c : K) := (a-b)*(a-c)
def curv (a b c : K) := 2*((a-b)+(a-c))

theorem degree_cubic (a b c : K) : (cubic a b c).natDegree = 3 := by
  rw [cubic,natDegree_mul ((monic_X_sub_C a).mul (monic_X_sub_C b)).ne_zero
    (monic_X_sub_C c).ne_zero,natDegree_mul (monic_X_sub_C a).ne_zero
    (monic_X_sub_C b).ne_zero]
  simp

theorem grad_at (a b c : K) : (derivative (cubic a b c)).eval a = grad a b c := by
  simp [cubic,derivative_mul,grad]

theorem curv_at (a b c : K) :
    (derivative (derivative (cubic a b c))).eval a = curv a b c := by
  simp [cubic,derivative_mul,curv]
  ring

theorem cyclic (a b c : K) : cubic a b c = cubic b c a := by unfold cubic; ring

theorem coprime (h : a ≠ b) : IsCoprime (X-C a) (X-C b) :=
  isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit

theorem combine_dvd {n : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : (X-C a)^n ∣ F) (hb : (X-C b)^n ∣ F) (hc : (X-C c)^n ∣ F) :
    cubic a b c ^ n ∣ F := by
  rw [cubic,mul_pow,mul_pow]
  exact ((coprime hca.symm).pow.mul_left (coprime hbc).pow).mul_dvd
    ((coprime hab).pow.mul_dvd ha hb) hc

/-- Data at the first site in cyclic order. The derivative is specified
without dividing by a root difference. -/
structure Reading (a b c δ d w : K) (L : K[X]) : Prop where
  value : L.eval a * d^3 = δ^9
  slope : 5*grad a b c*L.eval a*w +
    δ*(2*curv a b c*L.eval a+3*grad a b c*(derivative L).eval a)*d = 0

theorem Reading.agree [CharP K 1789] (h : Reading a b c δ d w L)
    (g : Reading a b c δ d w U) (hn : δ ≠ 0) (hb : a ≠ b) (hc : a ≠ c) :
    (X-C a)^2 ∣ L-U := by
  have hd : d ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 9 hn (by rw [← h.value]; simp)
  have he := mul_right_cancel₀ (pow_ne_zero 3 hd) (h.value.trans g.value.symm)
  have hf : (derivative L).eval a = (derivative U).eval a := by
    have hi : grad a b c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hc)
    have hj : (3:K) ≠ 0 := by simpa using (small_ne (K:=K) (n:=3) (by decide) (by decide))
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hn hj) hi) hd)
    have hs := h.slope
    rw [he] at hs
    linear_combination hs - g.slope
  by_cases hl : L-U = 0
  · rw [hl]; exact dvd_zero _
  exact (le_rootMultiplicity_iff hl).mp ((one_lt_rootMultiplicity_iff_isRoot hl).mpr
    ⟨show (L-U).eval a = 0 by rw [eval_sub,he,sub_self],
     show (derivative (L-U)).eval a = 0 by rw [map_sub,eval_sub,hf,sub_self]⟩)

theorem lift_cubic (hd : F.natDegree = 3) (hl : L.natDegree ≤ 9)
    (hu : U.natDegree ≤ 5) (h : F^2 ∣ L-U) :
    ∃ A, A.natDegree ≤ 3 ∧ L = U+F^2*A := by
  obtain ⟨A,ha⟩ := h
  refine ⟨A,?_,by linear_combination ha⟩
  by_cases h0 : A = 0
  · simp [h0]
  have hn := ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega)
  have hi := natDegree_sub_le L U
  rw [ha,natDegree_mul (pow_ne_zero 2 hn) h0,natDegree_pow,hd] at hi
  omega

end J2.ThreeEightyNine.Jet

module

public import J2.ThreeEightyNine.Jet.Packet

/-! # Removing the unknown linear denominator even at a coincident root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother

variable {K : Type*} [Field K] {a b c x y z u v w q t d e r s m : K} {L W : K[X]}
variable {N E : K[X]}

def interp (a b c x y z : K) :=
  C x*(X-C b)*(X-C c)+C y*(X-C c)*(X-C a)+C z*(X-C a)*(X-C b)

theorem rotate (a b c x y z : K) :
    interp a b c x y z = interp b c a y z x := by unfold interp; ring

theorem read_value (a b c x y z : K) :
    (interp a b c x y z).eval a = grad a b c*x := by
  simp [interp,grad]
  ring

theorem read_deriv (a b c x y z : K) :
    (derivative (interp a b c x y z)).eval a = tang a b c x y z := by
  simp [interp,tang,derivative_mul]
  ring

theorem interp_degree (a b c x y z : K) :
    (interp a b c x y z).natDegree ≤ 2 := by
  have hi (x a b : K) : (C x*(X-C a)*(X-C b)).natDegree ≤ 2 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    exact Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans (by simp)) 1
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (hi ..) (hi ..))) (hi ..))

theorem interp_eq (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hd : E.natDegree ≤ 2) (ha : E.eval a = grad a b c*x)
    (hb : E.eval b = grad b c a*y) (hc : E.eval c = grad c a b*z) :
    E = interp a b c x y z := by
  let D := interp a b c x y z
  have h₀ : (X-C a)^1 ∣ E-D := by
    rw [pow_one]
    exact dvd_iff_isRoot.mpr (show (E-D).eval a = 0 by rw [eval_sub,ha,read_value,sub_self])
  have h₁ : (X-C b)^1 ∣ E-D := by
    rw [pow_one]
    exact dvd_iff_isRoot.mpr (show (E-interp a b c x y z).eval b = 0 by rw [eval_sub,hb,rotate a b c x y z,read_value,sub_self])
  have h₂ : (X-C c)^1 ∣ E-D := by
    rw [pow_one]
    exact dvd_iff_isRoot.mpr (show (E-interp a b c x y z).eval c = 0 by
      rw [eval_sub,hc,rotate a b c x y z,rotate,read_value,sub_self])
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_natDegree_lt (combine_dvd hab hbc hca h₀ h₁ h₂)
  have h := natDegree_sub_le E D
  have hi := interp_degree a b c x y z
  rw [pow_one,degree_cubic]
  exact (h.trans (max_le hd hi)).trans_lt (by decide)

theorem congr_at (h : cubic a b c ^ 2 ∣ (X-C s)*N-E) :
    E.eval a = (a-s)*N.eval a ∧
    (derivative E).eval a = N.eval a+(a-s)*(derivative N).eval a := by
  obtain ⟨H,hH⟩ := h
  have he : E = (X-C s)*N-cubic a b c^2*H := by linear_combination -hH
  rw [he]
  have hr : (cubic a b c).eval a = 0 := by simp [cubic]
  simp [derivative_mul,derivative_pow,hr]

def offset (a b c x y z : K) (N : K[X]) :=
  (derivative N).eval a-tang a b c x y z

theorem first_offset (h : cubic a b c ^ 2 ∣ (X-C s)*N-E)
    (hx : N.eval a = grad a b c*x)
    (he : E = interp a b c ((a-s)*x) ((b-s)*y) ((c-s)*z)) :
    (a-s)*offset a b c x y z N = -(x+y+z)*grad a b c := by
  have hh := (congr_at h).2
  rw [he,read_deriv,hx] at hh
  unfold offset
  unfold grad tang at *
  linear_combination -hh

theorem relation (hab : a ≠ b) (hu : (a-s)*u = -q*grad a b c)
    (hv : (b-s)*v = -q*grad b c a) : u*v = -q*((b-c)*u+(a-c)*v) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  unfold grad at hu hv
  linear_combination v*hu-u*hv

theorem offsets (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hx : N.eval a = grad a b c*x) (hy : N.eval b = grad b c a*y)
    (hz : N.eval c = grad c a b*z)
    (h : cubic a b c ^ 2 ∣ (X-C s)*N-E) (hd : E.natDegree ≤ 2) :
    let u := offset a b c x y z N
    let v := offset b c a y z x N
    let w := offset c a b z x y N
    u*v = -(x+y+z)*((b-c)*u+(a-c)*v) ∧
    u*w = -(x+y+z)*((c-b)*u+(a-b)*w) ∧
    v*w = -(x+y+z)*((c-a)*v+(b-a)*w) := by
  have h' := h
  rw [cyclic] at h'
  have h'' := h'
  rw [cyclic] at h''
  have he : E = interp a b c ((a-s)*x) ((b-s)*y) ((c-s)*z) := interp_eq hab hbc hca hd
    (by rw [(congr_at h).1,hx]; ring) (by rw [(congr_at h').1,hy]; ring)
    (by rw [(congr_at h'').1,hz]; ring)
  have hu := first_offset h hx he
  rw [rotate] at he
  have hv := first_offset h' hy he
  rw [rotate] at he
  have hw := first_offset h'' hz he
  rw [show y+z+x = x+y+z by ring] at hv
  rw [show z+x+y = x+y+z by ring] at hw
  refine ⟨relation hab hu hv,?_,relation hbc hv hw⟩
  linear_combination relation hca hw hu

end J2.ThreeEightyNine.Jet

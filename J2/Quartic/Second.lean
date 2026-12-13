module

public import J2.Quartic.Trim

/-! # The inhomogeneous second variation

After the first variation is identified, its quadratic contribution is a
second derivative of the top equation plus a constant. This leaves just
one more linear differential operator.
-/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B D H F I G L S : Polynomial K} {J k : K}

def seed (A S : Polynomial K) (u : K) :=
  C u^2*A-8*C u*S*derivative A+8*S^2*derivative (derivative A)

def cube (B S : Polynomial K) (u : K) :=
  3*C u^2*B-12*C u*S*derivative B+8*S^2*derivative (derivative B)

def force (J : K) (L : Polynomial K) (u : K) := C J*(10*C u^2-2*L)

theorem seed_degree (ha : A.natDegree = 8) (hs : S.natDegree ≤ 1) (u : K) :
    (seed A S u).natDegree ≤ 8 := by
  refine natDegree_add_le_of_degree_le ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))) (natDegree_mul_le.trans ?_)
  · simp [ha]
  · have h₁ := natDegree_mul_le (p := 8) (q := C u)
    have h₂ := natDegree_mul_le (p := 8*C u) (q := S)
    norm_num [natDegree_derivative] at h₁ ⊢
    omega
  · have h₁ := natDegree_mul_le (p := 8) (q := S^2)
    norm_num [natDegree_pow,natDegree_derivative] at h₁ ⊢
    omega

theorem force_degree (hl : L.natDegree = 1) (hj : J ≠ 0) (u : K) :
    (force J L u).natDegree = 1 := by
  have hn : L ≠ 0 := ne_zero_of_natDegree_gt (show 0 < L.natDegree by omega)
  have ht : (2*L).natDegree = 1 := by
    rw [natDegree_mul (by norm_num) hn]
    simp [hl]
  rw [force,natDegree_C_mul hj,natDegree_sub_eq_right_of_natDegree_lt ?_,ht]
  rw [ht]
  exact lt_of_le_of_lt natDegree_mul_le (by norm_num)

namespace System
variable (h : System A B D H F I G L J)
include h

omit [CharZero K] in
set_option maxHeartbeats 800000 in
theorem reduced (u : K) (hu : derivative S = C u)
    (hd : D = 4*S*derivative A-2*derivative S*A)
    (hh : H-C k*A = 4*S*derivative B-3*derivative S*B) :
    2*A*derivative (I-C k*D-cube B S u)-derivative A*(I-C k*D-cube B S u)-
      3*derivative (F-seed A S u)*B = force J L u := by
  have h₂ := h.second
  rw [hu] at hd hh
  rw [eq_add_of_sub_eq hh,hd] at h₂
  have h₀ := congrArg derivative (congrArg derivative h.top)
  rw [hd]
  norm_num [cube,seed,force,derivative_mul,derivative_pow,hu,map_ofNat] at h₀ h₂ ⊢
  linear_combination h₂-8*S^2*h₀+10*C u^2*h.top

theorem second_form {V W M : Polynomial K} (hv : V.natDegree ≤ 8) (hm : M.natDegree = 1)
    (he : 2*A*derivative W-derivative A*W-3*derivative V*B = M) :
    ∃ (Z : Polynomial K) (b : K), Z.natDegree ≤ 2 ∧
      3*Z*derivative A-2*A*derivative Z = 3*C J*V-2*A*M+C b*C J := by
  let N := 2*A*W-3*B*V
  have hn : op 3 2 A N = 3*C J*V-2*A*M := by
    norm_num [N,op,derivative_mul,map_ofNat]
    linear_combination 3*V*h.top-2*A*he
  have hb : op 3 2 A B = -C J := by
    norm_num [op]
    linear_combination -h.top
  have hl : (op 3 2 A N).natDegree ≤ 7+2 := by
    rw [hn,mul_assoc,mul_assoc (2:Polynomial K)]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
      (natDegree_mul_le.trans ?_))
    · norm_num [natDegree_C_mul h.j]; omega
    · have := natDegree_mul_le (p := A) (q := M)
      rw [h.a,hm] at this
      norm_num; omega
  obtain ⟨b,hb'⟩ := trim (m := 3) (n := 2) (R := B) (by decide) h.a
    (by rw [h.b]; decide) (by rw [h.b]) (by rw [hb]; simp) hl
  refine ⟨N-C b*B,b,hb',?_⟩
  norm_num [op,derivative_mul,map_ofNat] at hn hb ⊢
  linear_combination hn-C b*hb

end System
end J2.Quartic

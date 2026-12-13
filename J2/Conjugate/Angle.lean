module

public import J2.Conjugate.Reduction
public import J2.Eleven.Angle

/-! # The first three rows with the quadratic correction -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Conjugate

variable {K : Type*} [Field K] {f g l : Polynomial K} {A U : Polynomial K} {r s t b : K} {B N p q S T : Polynomial K} {κ k c : K} {m : ℕ}
open Eleven Good

theorem exclude [CharZero K] [IsAlgClosed K] {D : Polynomial K}
    (h : Angle A B κ) (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0)
    (hs : S.coeff 0 = 0) (ht : T.coeff 0 = 0)
    (hl : Variation 6 A B p q) (hh : Second A B p q S T)
    (hd : p.natDegree ≤ 9) (hs' : S.natDegree ≤ 9)
    (hc : c ≠ 0) (he : X*D = X*S+C c*(2*X*derivative A-3*A))
    (hb : (3*A*D-p^2).natDegree ≤ 12) : False := by
  obtain ⟨k,b,hk,hq'⟩ := h.linear hp hq hl hd
  obtain ⟨U,hu,hU⟩ := h.second hk hq' hh hs ht hs'
  have hz := compare_second hk hU (e := 0) (b := 0) (D := p) (E := S) (by simp) (by simp)
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hz
  have hw : cone A U (6*k^2) (6*c) = 60*(X*(3*A*D-p^2)) := by
    rw [cone,map_mul,map_ofNat]
    linear_combination X*hz-180*A*he
  apply obstruction h.corner ((natDegree_C_mul_le ..).trans h.da.le) hu
    (r := 6*k^2) (mul_ne_zero (by norm_num : (6:K) ≠ 0) hc)
  rw [cone_scale,hw,← map_ofNat C (n := 60)]
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_C_mul_le ..).trans
  exact natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le hb)

end J2.Conjugate

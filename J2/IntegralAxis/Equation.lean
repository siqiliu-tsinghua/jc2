module

public import J2.IntegralAxis.Leading

/-! # The angular jet and the scalar cubic-root equation -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

def RHS (k : ℕ) (a b c : K) (f : Polynomial K) :=
  C a*spin k 0 1 0 f+X*spin k 0 b c f

theorem mirror_corrected (hk : 0 < k) (ha : A.natDegree = 3*k) (a b c : K) :
    reflect (3*k+1) (corrected k a b c A) = RHS (3*k) a b c (reflect (3*k) A) := by
  have hn : 0 < 3*k := by omega
  rw [corrected,mul_assoc,reflect_add,reflect_C_mul,mirror_X ((flow_le ..).trans ha.le),
    mirror_succ ((flow_le k 3 b c _).trans ha.le),
    mirror_flow ha.le hn (show 3*k = 3*k+0 by omega),
    mirror_flow ha.le hn (show 3*k = 3*k+0 by omega),RHS]

theorem rhs_cube (he : Agree q f (φ^3)) (k : ℕ) (a b c : K) :
    Agree q (RHS (3*k) a b c f) (3*φ^2*RHS k a b c φ) := by
  have hl := ((Agree.refl (C a)).mul (spin_congr he (3*k) 0 1 0)).add
    ((Agree.refl X).mul (spin_congr he (3*k) 0 b c))
  rw [first_spin,first_spin] at hl
  rw [RHS,RHS]
  convert hl using 1
  ring

variable [CharZero K]

theorem Layout.equation (h : Layout k s u j v w a b c d A B H M) (hz : A.coeff (3*k-1) = 0)
    (hφ : φ.eval 0 = 1) (he : Agree (2*k+2) (reflect (3*k) A) (φ^3)) :
    Agree (2*k+2) (X*cubeFlow k s u φ) (RHS k a b c φ) := by
  have hk := h.hk
  have ha := h.degA
  have ht := triple_low (k := k) (i := 1) s u (flow_drop s u ha.le (by omega)) h.degH h.degM
  have hm := congrArg (reflect (3*k+1)) (h.leading hz).2
  rw [reflect_sub,← Nat.cast_ofNat (R := Polynomial K) (n := 4),mirror_nat,mirror_nat,
    Nat.cast_ofNat,mirror_succ ht.le,mirror_corrected hk ha,reflect_C] at hm
  have hl : Agree (2*k+2)
      (X*reflect (3*k) (triple k 1 s u (flow k 3 s u A) H M))
      (RHS (3*k) a b c (reflect (3*k) A)) := by
    apply cancel_jet (f := 4) (by simp)
    unfold Agree
    rw [hm,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  have hh := gain_jet (by simp : (X:Polynomial K).coeff 0 = 0)
    (h.cube hφ (he.lower (by omega)))
  apply cancel_jet (f := 3*φ^2) (by simp [hφ])
  rw [mul_left_comm _ X]
  exact hh.symm.trans (hl.trans (rhs_cube he k a b c))

theorem Layout.angle_jet (h : Layout k s u j v w a b c d A B H M) (ha : A.Monic) (hb : B.Monic) :
    Jet 4 3 (7*k-1) (reflect (3*k) A) (reflect (4*k) B) ∧
    GD.theta 4 3 (reflect (3*k) A) (reflect (4*k) B) = C j*X^(7*k-1) := by
  have hk := h.hk
  have hv := GD.reflect_theta h.degA.le h.degB.le (m := 4) (n := 3) (by omega)
  replace hv := congrArg Neg.neg hv
  rw [← reflect_neg,← br_theta,h.angle,mul_comm X,
    ← pow_one X,reflect_C_mul_X_pow,revAt_le (by omega),neg_neg,show 3*k+4*k = 7*k by omega] at hv
  refine ⟨?_,hv.symm⟩
  have hf : (reflect (3*k) A).eval 0 = 1 := by rw [← h.degA]; exact reverse_origin ha
  have hg : (reflect (4*k) B).eval 0 = 1 := by rw [← h.degB]; exact reverse_origin hb
  apply (jet_iff (by decide : 0 < 3) hf hg).mpr
  rw [← hv]
  exact dvd_mul_left _ _

end J2.IntegralAxis

module

public import J2.TwoTwenty.Root
public import J2.GD.Jet.Agree

/-! # Passing the centered equations to any normalized fractional jet -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial GD

variable {K : Type*} [Field K] {a c : K} {r : ℕ} {f g k b T : Polynomial K}

theorem Scalar.change (h : Scalar r f a c b T) (hw : Agree 31 g f) : Scalar r g a c b T := by
  refine ⟨h.origin,?_,h.fourth,h.degree,h.last,?_⟩
  · refine Agree.dvd ?_ h.first
    unfold action
    have hg := hw.lower (show 5 ≤ 31 by decide)
    exact ((Agree.mul (Agree.refl _) hg).sub ((Agree.refl _).mul hg.radial)).add
      ((Agree.refl _).mul hg)
  · refine Agree.dvd ?_ h.variance
    simp only [operator,centered,flow,action]
    repeat' first | exact hw | exact Agree.refl _ | apply Agree.sub |
      apply Agree.add | apply Agree.radial | apply Agree.pow | apply Agree.mul

local notation "D" => GD.radial

structure Root (k : Polynomial K) (a c : K) (b T : Polynomial K) : Prop where
  unit : k.eval 0 = 1
  origin : b.coeff 0 = -1
  first : X^5 ∣ transportRoot k (horizontal a) (verticalPart a)+b*k
  fourth : quartic c (b.coeff 1) (b.coeff 2) (b.coeff 3) (b.coeff 4) = 0
  degree : T.natDegree ≤ 23
  last : T.coeff 23 = 10*c
  variance : X^31 ∣ k*D T-5*D k*T+X^21*correction c k (horizontal a) (verticalPart a)

theorem Scalar.root [CharZero K] (h : Scalar r f a c b T) (hk : Jet 1 r 31 f k) :
    Root k a c b T := by
  have hr := hk.den
  have hh := hk.congr
  rw [pow_one] at hh
  have hw := h.change hh
  obtain _|j := r
  · omega
  refine ⟨hk.value,h.origin,?_,h.fourth,h.degree,h.last,?_⟩
  · have he := hw.first
    rw [action_root,show (↑(j+1:ℕ):Polynomial K)*b*k^(j+1) =
      ((j:Polynomial K)+1)*k^j*(b*k) by rw [Nat.cast_add,Nat.cast_one,pow_succ]; ring,
      ← mul_add] at he
    refine (xpow_cancel ?_).mp he
    rw [eval_mul,eval_pow,hk.value,one_pow,mul_one,eval_add,eval_natCast,eval_one]
    exact_mod_cast Nat.succ_ne_zero j
  · have he := hw.variance
    rw [variance_root] at he
    refine (xpow_cancel ?_).mp he
    simp only [eval_mul,eval_pow,eval_add,eval_natCast,eval_one,hk.value,one_pow,mul_one]
    exact pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero j)

end J2.TwoTwenty

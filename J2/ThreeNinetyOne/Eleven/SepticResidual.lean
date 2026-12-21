module

public import J2.ThreeNinetyOne.Eleven.SepticJoined
public import J2.ThreeNinetyOne.Eleven.TangentTail

/-! # Coefficient identities beyond the two initial strips -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
variable {J : K}

/-- Remove a column while retaining the full residual in degrees ≥ 12. -/
def Remainder (h w : K[X]) (m n k : ℕ) (a b : K) (g f : ℕ → K) :=
  ∀ i, k ≤ i → b*f i = a*g i + b*Tangent.stripe h w m n k i

theorem Remainder.step {g f : ℕ → K} (x : Remainder h w m n k a b g f)
    (hh : h.coeff 0 = 1) (hk : f k = 0) :
    Remainder h w m n (k+1) a (b*((n+k:ℕ):K)) (peel h.coeff m n k g) f := by
  intro i hi
  have hx := x i (by omega)
  have hy := x k le_rfl
  rw [stripe_succ h w m n (by omega : k < i)] at hx
  rw [stripe_diag hh,hk] at hy
  rw [peel,back,ite_eq_left (by omega : k ≤ i)]
  linear_combination ((n+k:ℕ):K)*hx -
    ((((n+k:ℕ):K)-((m*(i-k):ℕ):K))*h.coeff (i-k))*hy

theorem Joined.vanish2 (x : Joined h w l u v z J c e) (hi : i < 12) :
    (rest2 h w u v z J).coeff i = 0 := by
  rw [rest2,coeff_sub,x.two.eqn.coeff hi,sub_self]

theorem Joined.vanish3 (x : Joined h w l u v z J c e) (hi : i < 12) :
    (rest3 h l u v z J).coeff i = 0 := by
  rw [rest3,coeff_sub,x.three.eqn.coeff hi,sub_self]

def row2 (h : ℕ → K) (u v z a : K) (i : ℕ) :=
  low2 h u v z (2+i) / (37*38) - a*high2 h i

def row3 (h : ℕ → K) (u v z a : K) (i : ℕ) :=
  low3 h u v z (3+i) / (31*32*33) - a*high3 h i

variable [CharZero K]

theorem Joined.second (x : Joined h w l u v z J c e) (hh : h.coeff 0 = 1) (i : ℕ) :
    (rest2 h w u v z J).coeff (2+i) = 7*J*row2 h.coeff u v z (c/J) i := by
  have ha : Remainder h w 7 37 0 (7*J) 1 (force2 h.coeff u v z)
      (rest2 h w u v z J).coeff := by
    intro j _
    rw [rest2,coeff_sub,force2_eq,stripe_zero,← map_ofNat C 7,
      ← map_mul C,coeff_C_mul]
    ring
  have hb := ((ha.step hh (x.vanish2 (by decide))).step hh
    (x.vanish2 (by decide))) (2+i) (by omega)
  rw [stripe_second x.two] at hb
  push_cast at hb
  unfold row2 low2
  rw [mul_sub,← mul_assoc (7*J),show 7*J*(c/J) = 7*c by field_simp [x.src]]
  linear_combination (1/(37*38))*hb

theorem Joined.third (x : Joined h w l u v z J c e) (hh : h.coeff 0 = 1) (i : ℕ) :
    (rest3 h l u v z J).coeff (3+i) = J*row3 h.coeff u v z (e/J) i := by
  have ha : Remainder h l 6 31 0 J 1 (force3 h.coeff u v z)
      (rest3 h l u v z J).coeff := by
    intro j _
    rw [rest3,coeff_sub,force3_eq,stripe_zero,← map_ofNat C 6,
      ← map_neg C,← map_mul C,coeff_C_mul]
    ring
  have hb := (((ha.step hh (x.vanish3 (by decide))).step hh
    (x.vanish3 (by decide))).step hh (x.vanish3 (by decide))) (3+i) (by omega)
  rw [stripe_third x.three] at hb
  push_cast at hb
  unfold row3 low3
  rw [mul_sub,← mul_assoc J,show J*(e/J) = e by field_simp [x.src]]
  linear_combination (1/(31*32*33))*hb

end Septic

end J2.ThreeNinetyOne.Eleven

module

public import J2.ThreeEightyFour.AtlasCorrections
import J2.Local.Corrections
import J2.Approx.Nonzero

/-! # Completing the square in the corrected norm -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

def adjustP (t : K) (P : Plane K) := P+C t*x K^16

def adjustQ (a b : K) (P Q : Plane K) := Q-C a*(x K^8*P)-C b*x K^24

theorem adjust_norm (P Q : Plane K) (t a b : K) :
    adjustQ a b P Q ^ 2 - adjustP t P ^ 3 =
      Q^2-P^3-C (2*a)*(x K^8*(P*Q))-C (3*t-a^2)*(x K^16*P^2)-C (2*b)*(x K^24*Q)
      + C (2*a*b-3*t^2)*(x K^32*P)+C (b^2-t^3)*x K^48 := by
  simp only [adjustP,adjustQ,map_mul,map_sub,map_pow,map_ofNat]
  ring

theorem localJac_shift (E : ℤ) (m : ℕ) (P Q : Plane K) (t : K) :
    localJac E m P (Q-C t*x K^m) = localJac E m P Q := by
  have hh := localJac_pad (Int.natCast_nonneg m) E P 1
  rw [sub_zero,Int.toNat_natCast,mul_one,show localJac E 0 P 1 = 0 by
    simp [localJac,radial],mul_zero] at hh
  rw [localJac_sub,localJac_C_mul,hh,mul_zero,sub_zero]

theorem adjust_jac (P Q : Plane K) (t a b : K) :
    localJac 16 24 (adjustP t P) (adjustQ a b P Q) = localJac 16 24 P Q := by
  have hu (Q : Plane K) : localJac 16 24 (adjustP t P) Q = localJac 16 24 P Q := by
    have hh := localJac_shift 24 16 Q P (-t)
    norm_num only [Int.cast_ofNat, map_neg, neg_mul, sub_neg_eq_add] at hh
    rw [adjustP,localJac_swap,hh,← localJac_swap]
  have hv := localJac_shift 16 24 P (Q-C a*(x K^8*P)) b
  norm_num only [Int.cast_ofNat] at hv
  have hw := localJac_pad (by decide : (16:ℤ) ≤ 24) 16 P P
  change localJac 16 24 P (x K^8*P) = x K^8*localJac 16 16 P P at hw
  rw [hu,adjustQ,hv,localJac_sub,localJac_C_mul,hw,
    show localJac 16 16 P P = 0 by unfold localJac; ring,mul_zero,mul_zero,sub_zero]

@[simp] theorem border_adjustP (t : K) (P : Plane K) : border (adjustP t P) = border P := by
  simp [adjustP]

@[simp] theorem border_adjustQ (a b : K) (P Q : Plane K) :
    border (adjustQ a b P Q) = border Q := by
  simp [adjustQ]

theorem Sweep.corrected [CharZero K] (h : Sweep P Q f g d) :
    ∃ t a b : K, Bound hor (adjustQ a b P Q ^ 2 - adjustP t P ^ 3) (-38) := by
  obtain ⟨a,b,c,hh⟩ := h.correct
  refine ⟨(b+(a/2)^2)/3,a/2,c/2,?_⟩
  rw [adjust_norm,show 2*(a/2) = a by ring,show 2*(c/2) = c by ring,
    show 3*((b+(a/2)^2)/3)-(a/2)^2 = b by ring]
  have hp : Bound hor P (-8) := h.guide.lead.top.bound
  have hx := bound_x K hor
  exact (hh.add ((((hx.pow 32).mul hp).mono (by decide)).C_mul _)).add
    (((hx.pow 48).mono (by decide)).C_mul _)

theorem Light.adjust (h : Light R G v) (t e l : K) :
    Light (adjustP t R) (adjustQ e l R G) v := by
  obtain ⟨c,W,hc,hw,hr,hg⟩ := h
  have hx : Bound light (x K*W) (-3) :=
    (bound_x K light).mul (show Bound light W 0 from nonpos W 11 3)
  refine ⟨c,W,hc,hw,?_,?_⟩
  · rw [adjustP,map_add,map_mul,map_pow,subst_C,subst_x]
    exact hr.add (((hx.pow 16).C_mul _).mono (by decide))
  · simp only [adjustQ,map_sub,map_mul,map_pow,subst_C,subst_x]
    exact (hg.sub ((((hx.pow 8).mul hr).C_mul _).mono (by decide))).sub
      (((hx.pow 24).C_mul _).mono (by decide))

end J2.ThreeEightyFour.Atlas

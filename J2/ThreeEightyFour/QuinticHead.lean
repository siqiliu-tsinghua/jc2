module

public import J2.ThreeEightyFour.QuinticBoard
public import J2.GD.Jet.Theta
public import J2.GD.Jet.Agree
import J2.Residue.Terminal

/-! # The leading polynomials of degrees twelve and fifteen and their five gaps -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

omit [IsAlgClosed K]
variable {R : K[X]}

structure Seed (f G R : K[X]) : Prop where
  left : f.natDegree = 12
  right : G.natDegree = 15
  root : Jet 1 5 27 f R
  pair : Jet 6 5 27 f G
  four : R.coeff 4 = 0
  five : R.coeff 5 = 0
  seven : (R^2).coeff 7 = 0
  ten : (R^3).coeff 10 = 0
  thirteen : (R^4).coeff 13 = 0

omit [CharZero K] in
theorem origin (P : Plane K) : (border P).eval 0 = entry P 0 0 := by
  rw [← coeff_zero_eq_eval_zero,border_coeff,entry]

omit [CharZero K] in
theorem Board.theta (h : Board P Q J) :
    GD.theta 6 5 (border P) (border Q) = C J*X^27 := by
  have he := congrArg border h.eqn
  have hu (W : Plane K) (n : ℤ) : border (J2.radial n W) = (n:K[X])*border W := by
    simp [J2.radial]
  simp only [bracket,hu,dy,map_sub,map_mul,map_ofNat,map_natCast,map_pow,border_y,
    border_dy,border_C] at he
  norm_num at he
  simp only [GD.theta,GD.radial,Nat.cast_ofNat]
  linear_combination he

omit [CharZero K] in
theorem Board.degrees (h : Board P Q J) :
    (border P).natDegree = 12 ∧ (border Q).natDegree = 15 := by
  have h₁ : (border P).natDegree ≤ 12 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [border_coeff]
    by_contra hn
    have := h.sp hn
    omega
  have h₂ : (border Q).natDegree ≤ 15 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [border_coeff]
    by_contra hn
    have := h.sq hn
    omega
  have hh := theta_le 6 5 (border P) (border Q)
  rw [h.theta,natDegree_C_mul h.nz,natDegree_X_pow] at hh
  omega

omit [CharZero K] in
theorem root_power (hr : Jet 1 5 q f R) (b : ℕ) :
    Jet b 5 q f (R^b) := by
  refine ⟨hr.den,hr.base,by rw [eval_pow,hr.value,one_pow],?_⟩
  have he := hr.congr.pow b
  rw [pow_one] at he
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact he

theorem Root.gap (h : Root b P T) (hr : Jet 1 5 27 (border P) R)
    (hi : 3*b < i) (hi' : i < 27) (hl : 3*i < 8*(b+1)) :
    (R^b).coeff i = 0 := by
  have ht : Jet b 5 (i+1) (border P) (border T) := by
    refine ⟨hr.den,hr.base,(origin T).trans h.unit,X_pow_dvd_iff.mpr ?_⟩
    intro j hj
    have hm := h.mask (n := 0) (t := j) (by omega)
    rw [entry,← border_coeff,map_sub,map_pow,map_pow,coeff_sub,sub_eq_zero] at hm
    rw [coeff_sub,hm,sub_self]
  rw [((root_power hr b).lower (by omega : i+1 ≤ 27)).unique ht _ (by omega),border_coeff]
  exact h.small hi

theorem Board.seed (h : Board P Q J) : ∃ R, Seed (border P) (border Q) R := by
  obtain ⟨R,hr⟩ := jet_exists 1 27 (by decide : 0 < 5) ((origin P).trans h.p)
  obtain ⟨_,ht⟩ := h.roots 1 (by decide) (by decide)
  obtain ⟨_,hu⟩ := h.roots 2 (by decide) (by decide)
  obtain ⟨_,hv⟩ := h.roots 3 (by decide) (by decide)
  obtain ⟨_,hw⟩ := h.roots 4 (by decide) (by decide)
  refine ⟨R,h.degrees.1,h.degrees.2,hr,
    (jet_iff hr.den hr.base ((origin Q).trans h.q)).mpr (by rw [h.theta]; exact dvd_mul_left _ _),
    ?_,?_,hu.gap hr (by decide) (by decide) (by decide),
    hv.gap hr (by decide) (by decide) (by decide),hw.gap hr (by decide) (by decide) (by decide)⟩
  · simpa only [pow_one] using ht.gap hr (i := 4) (by decide) (by decide) (by decide)
  · simpa only [pow_one] using ht.gap hr (i := 5) (by decide) (by decide) (by decide)

end J2.ThreeEightyFour.Quintic

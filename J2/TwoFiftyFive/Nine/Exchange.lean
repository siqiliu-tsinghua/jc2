module

public import J2.TwoFiftyFive.Nine.Frame
public import J2.Moment.Turn

/-! # The common exchange s = h² D(Z) and its exact source -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
  {e i j : ℕ}

open TwoHundred.Seven (light)

structure ExchangeData (e : ℕ) (P T : Plane K) (a : K) (D : Polynomial K) : Prop extends
    Frame e P a D where
  nz : a ≠ 0
  dm : D.Monic
  dd : D.natDegree = 2
  eqn : Exchange.scale 2 D T = vertical D^(2*e)*light e P

theorem Frame.exchange (h : Frame e P a D) (ha : a ≠ 0) (hm : D.Monic)
    (hd : D.natDegree = 2) : ∃ T, ExchangeData e P T a D := by
  obtain ⟨T,he⟩ := Exchange.inverse (k := 2*e) (by decide : 0 < 2)
    hm.ne_zero h.grid h.box h.divisible
  exact ⟨T,h,ha,hm,hd,he⟩

namespace ExchangeData
variable (h : ExchangeData e P T a D)
include h

theorem row_eq (i : ℕ) : D^i*coeffX T i = D^(2*e)*coeffX (light e P) (2*i) := by
  rw [← Exchange.row (by decide : 0 < 2),h.eqn,← map_pow,coeffX_vertical_mul]

theorem row (hi : i ≤ 2*e) : coeffX T i = D^(2*e-i)*coeffX (light e P) (2*i) := by
  apply mul_left_cancel₀ (pow_ne_zero i h.dm.ne_zero)
  rw [h.row_eq,← mul_assoc,← pow_add,Nat.add_sub_of_le hi]

theorem initial : ∃ c : K, c ≠ 0 ∧ border T = C c*D^(2*e)*X^e := by
  obtain ⟨c,hc,he⟩ := h.toFrame.initial
  refine ⟨c,hc,?_⟩
  rw [← coeffX_zero,h.row (Nat.zero_le _),Nat.sub_zero,mul_zero,coeffX_zero,he]
  ring

theorem light_dvd (hi : i ≤ 2*e) :
    ∃ p : Polynomial K, coeffX T i = D^(2*e-i)*p ∧
      ∀ j, i+2*j < 2*e → p.coeff j = 0 := by
  refine ⟨_,h.row hi,?_⟩
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have hh := h.bounds (MvPolynomial.mem_support_iff.mpr hn)
  rw [idx_left,idx_right] at hh
  omega

theorem box : Moment.Box T (12*e) (5*e) := by
  have hv (m : Exponent) (hm : m ∈ T.support) : m 0 ≤ 12*e ∧ m 1 ≤ 5*e := by
    have ht : (coeffX T (m 0)).coeff (m 1) ≠ 0 := by
      rw [coeffX_coeff,entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp hm
    have hn : coeffX T (m 0) ≠ 0 := fun he => ht (by rw [he,coeff_zero])
    have h₁ := Polynomial.le_natDegree_of_ne_zero ht
    have hs : coeffX (light e P) (2*m 0) ≠ 0 := fun hz =>
      mul_ne_zero (pow_ne_zero _ h.dm.ne_zero) hn (by rw [h.row_eq,hz,mul_zero])
    have h₂ := coeff_natDegree.trans_ne (leadingCoeff_ne_zero.mpr hs)
    rw [coeffX_coeff] at h₂
    have h₃ := h.bounds (MvPolynomial.mem_support_iff.mpr h₂)
    rw [idx_left,idx_right] at h₃
    have hd := congrArg natDegree (h.row_eq (m 0))
    rw [natDegree_mul (pow_ne_zero _ h.dm.ne_zero) hn,
      natDegree_mul (pow_ne_zero _ h.dm.ne_zero) hs,natDegree_pow,natDegree_pow,h.dd] at hd
    omega
  exact ⟨fun m hm => by rw [wt_axis]; exact_mod_cast (hv m hm).1,
    fun m hm => by rw [wt_axis]; exact_mod_cast (hv m hm).2⟩

end ExchangeData

theorem Sheet.exchange [CharZero K] [IsAlgClosed K] (h : Sheet P Q R f g a J) :
    ∃ D T U, ExchangeData 2 P T a D ∧ ExchangeData 3 Q U a D ∧
      localJac 4 6 T U = MvPolynomial.C (J/2)*x K^9*vertical D := by
  obtain ⟨D,hm,hd,hp,hq⟩ := h.frames
  obtain ⟨T,ht⟩ := hp.exchange h.nz hm hd
  obtain ⟨U,hu⟩ := hq.exchange h.nz hm hd
  have hj : localJac 8 12 (light 2 P) (light 3 Q) = MvPolynomial.C J*x K^18 := by
    have he := inward_source hp.floor hq.floor h.equation
    rw [Int.cast_one,one_mul J] at he
    exact he
  refine ⟨D,T,U,ht,hu,?_⟩
  have he := Exchange.source (n := 9) (by decide : 0 < 2)
    hm.ne_zero ht.eqn hu.eqn hj rfl
  norm_num at he
  exact he

end J2.TwoFiftyFive.Nine

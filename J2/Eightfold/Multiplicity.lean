module

public import J2.Eightfold.Exact
public import J2.Univariate.RootPower

/-! # A repeated root in the complementary factor of an eightfold angle -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Light
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] [CharZero K] {F : Family K}
  {A B D t u G R : Polynomial K} {d J z : K}

theorem nat_unit {a : ℕ} (ha : 0 < a) : IsUnit (a:Polynomial K) := by
  rw [← C_eq_natCast,isUnit_C,isUnit_iff_ne_zero]
  exact Nat.cast_ne_zero.mpr ha.ne'

theorem at_eight (ho : F.poly.rootMultiplicity z = 8)
    (ha : (X-C z)^26 ∣ A) (hu : u ≠ 0) (ht : t ≠ 0) (hd : D ≠ 0)
    (h₁ : u.rootMultiplicity z+D.rootMultiplicity z = 56)
    (h₂ : 3*u.rootMultiplicity z+t.rootMultiplicity z = 169)
    (he : 4*u-3*(A+3*t^2)^2 = C d*X^4*F.poly^6*D^2) :
    D.rootMultiplicity z = 4 := by
  let W := X-C z
  have hv : W^48 ∣ C d*X^4*F.poly^6 := by
    apply dvd_mul_of_dvd_right
    rw [show (48:ℕ) = 8*6 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd ((le_rootMultiplicity_iff F.ne).mp ho.ge) _
  have h₃ : IsUnit (3:Polynomial K) := nat_unit (by decide : 0 < 3)
  have h₄ : IsUnit (4:Polynomial K) := nat_unit (by decide : 0 < 4)
  by_cases hlt : D.rootMultiplicity z < 4
  · have hh : W^48 ∣ 4*u-3*(A+3*t^2)^2 := by rw [he]; exact dvd_mul_of_dvd_left hv _
    have hh' : W^48 ∣ 4*u := dvd_mul_of_dvd_right ((le_rootMultiplicity_iff hu).mp (by omega)) _
    have hp := h₃.dvd_mul_left.mp ((dvd_sub_right hh').mp hh)
    rw [show (48:ℕ) = 24*2 by decide,pow_mul,
      UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)] at hp
    have hp' : W^24 ∣ 3*t^2 := by
      have hm : W^24 ∣ A := (pow_dvd_pow W (by decide : 24 ≤ 26)).trans ha
      exact (dvd_add_right hm).mp hp
    have := (le_rootMultiplicity_iff (pow_ne_zero 2 ht)).mpr (h₃.dvd_mul_left.mp hp')
    rw [order_pow ht] at this
    omega
  have ht' : W^26 ∣ t^2 := by
    rw [← le_rootMultiplicity_iff (pow_ne_zero _ ht),order_pow ht]
    omega
  have hw : W^52 ∣ 3*(A+3*t^2)^2 := by
    rw [show (52:ℕ) = 26*2 by decide,pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_add ha (dvd_mul_of_dvd_right ht' _)) _) _
  have hh : W^52 ∣ 4*u-3*(A+3*t^2)^2 := by
    rw [he,show (52:ℕ) = 48+4 by decide,pow_add]
    apply mul_dvd_mul hv
    rw [← le_rootMultiplicity_iff (pow_ne_zero 2 hd),order_pow hd]
    omega
  have := (le_rootMultiplicity_iff hu).mpr (h₄.dvd_mul_left.mp ((dvd_sub_left hw).mp hh))
  omega

def Positions (F : Family K) (A : Polynomial K) : Prop :=
  ∀ z : K, F.poly.eval z = 0 →
    F.poly.rootMultiplicity z = 1 ∨ (F.poly.rootMultiplicity z = 8 ∧ (X-C z)^26 ∣ A)

theorem Positions.order (h : Positions F A) (hz : F.poly.eval z = 0) (hj : J ≠ 0)
    (ht : u^3*t ≠ 0) (he : C J*F.poly^22 = -3*ode F 13 (u^3*t)) :
    3*u.rootMultiplicity z+t.rootMultiplicity z = 21*F.poly.rootMultiplicity z+1 := by
  have ho := order_at hz (by rcases h z hz with e|⟨e,_⟩ <;> rw [e] <;> decide) hj ht he
  rw [rootMultiplicity_mul ht,order_pow (show u ≠ 0 by intro he; simp [he] at ht)] at ho
  exact ho

theorem Positions.factor [IsAlgClosed K] (h : Positions F A) (hj : J ≠ 0)
    (he : C J*F.poly^22 = -3*ode F 13 (u^3*t)) (hs : Cuts F.poly G A B u t)
    (hc : t^3+A*t+B = 0) (hr : 4*R = (u*(A+3*t^2))^2) (hk : u^3-3*R = C d*s F^4) :
    ∃ D : Polynomial K, D ≠ 0 ∧ F.poly^7 = u*D ∧
      ∀ z : K, (F.poly.rootMultiplicity z ≤ 1 ∧ D.rootMultiplicity z = 0) ∨
        (F.poly.rootMultiplicity z = 8 ∧ D.rootMultiplicity z = 4) := by
  have ht : u^3*t ≠ 0 := by
    intro hz
    simp [hz,ode,hj,F.ne] at he
  have hu : u ≠ 0 := fun hh => ht (by simp [hh])
  have ht' := right_ne_zero_of_mul ht
  have hd : u ∣ F.poly^7 := by
    apply dvd_orders hu
    intro z
    rw [order_pow F.ne]
    by_cases hz : u.eval z = 0
    · have := h.order (root hj he hz) hj ht he
      omega
    rw [rootMultiplicity_eq_zero hz]
    omega
  obtain ⟨D,hD⟩ := hd
  have hdn := right_ne_zero_of_mul (hD ▸ pow_ne_zero 7 F.ne : u*D ≠ 0)
  have hw := power_equation hD hr hk
  refine ⟨D,hdn,hD,fun z => ?_⟩
  have ho := congrArg (rootMultiplicity z) hD
  rw [order_pow F.ne,rootMultiplicity_mul (mul_ne_zero hu hdn)] at ho
  by_cases hz : F.poly.eval z = 0
  · have hi := h.order hz hj ht he
    rcases h z hz with h₁|⟨h₈,ha⟩
    · refine .inl ⟨h₁.le,?_⟩
      by_contra hn
      have hdv := dvd_iff_isRoot.mpr ((rootMultiplicity_pos hdn).mp
        (Nat.pos_of_ne_zero hn))
      exact at_simple h₁ hs hD hc hdv ((le_rootMultiplicity_iff ht').mp (by omega)) hw
    exact .inr ⟨h₈,at_eight h₈ ha hu ht' hdn (by omega) (by omega) hw⟩
  have := rootMultiplicity_eq_zero (show ¬ F.poly.IsRoot z from hz)
  exact .inl ⟨by omega,by omega⟩

end J2.Eightfold.Light

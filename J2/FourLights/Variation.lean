module

public import J2.FourLights.Gap
public import J2.GD.IntegralVariation

/-! # Two variations at the octuple angle and its nonzero terminal traces -/

@[expose] public section
noncomputable section
namespace J2.FourLights
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] {A B p q W : K[X]} {u L k c : K}

open GD Eightfold Eightfold.Angle

theorem traces (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0) (hn : L ≠ 0) :
    ¬ NoResidue A B ∧ ¬ NoResidue A (X^3*B) := by
  obtain ⟨a,b,t,d,e,ha⟩ := representation h hu
  obtain ⟨g,s⟩ := Octuple.rows h hu ha
  have read {j : ℕ} (hv : NoResidue A (X^j*B)) : Octuple.Trace A B 1 j 0 := by
    obtain ⟨R,hr,hd⟩ := hv
    rw [h.da] at hr
    exact ⟨R,(degree_lt_iff_coeff_zero R 16).mpr
      (fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)),
      by rw [zero_mul];exact coeff_eq_zero_of_natDegree_lt (by omega),
      by rwa [map_one,one_mul]⟩
  constructor
  · intro hv
    have he := Octuple.trace0 h hu ha g (read (j := 0) (by simpa using hv))
    exact mul_ne_zero (mul_ne_zero one_ne_zero hu) (s.nonzero hn).1 he.symm
  intro hv
  have he := Octuple.trace3 h hu ha g (read hv)
  exact mul_ne_zero (mul_ne_zero one_ne_zero hu) (s.nonzero hn).2 he.symm

/-- Multiplication by B compares the determinant to the first
variation of the difference of powers, removing degree 36. -/
theorem small (h : EndForm 2 3 8 3 A B u L) (hn : L ≠ 0)
    (hp : p.natDegree ≤ 15) (hg : (2*B*q-3*A^2*p).natDegree ≤ 39) :
    (3*B*p-2*A*q).natDegree ≤ 31 := by
  by_cases hw : 3*B*p-2*A*q = 0
  · simp [hw]
  have hl := (h.power_gap (by decide) (by decide) (by decide) hn).2
  rw [h.da,h.db] at hl
  have hb : B ≠ 0 := ne_zero_of_natDegree_gt (by rw [h.db];decide : 0 < B.natDegree)
  have hh : B*(3*B*p-2*A*q) = 3*((B^2-A^3)*p)-A*(2*B*q-3*A^2*p) := by ring
  have hd := natDegree_sub_le (3*((B^2-A^3)*p)) (A*(2*B*q-3*A^2*p))
  rw [← hh,natDegree_mul hb hw,h.db] at hd
  have h₁ := (natDegree_mul_le (p := (3:K[X])) (q := (B^2-A^3)*p)).trans
    (Nat.add_le_add_left natDegree_mul_le _)
  rw [natDegree_ofNat] at h₁
  have h₂ := natDegree_mul_le (p := A) (q := (2*B*q-3*A^2*p))
  rw [h.da] at h₂
  omega

theorem first_zero (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0) (hn : L ≠ 0)
    (hp : p.natDegree ≤ 15) (hg : (2*B*q-3*A^2*p).natDegree ≤ 39)
    (h₁ : 3*p*derivative B-6*derivative p*B + 4*A*derivative q-5*derivative A*q = 0)
    (hv : NoResidue (A^2) (A*(X*q)-p*(X*B))) : p = 0 ∧ q = 0 := by
  have hL := h.eqn
  norm_num at hL
  let W := 3*B*p-2*A*q
  have ht : theta 9 4 A W = C (-9*L)*(X*p) := by
    rw [theta_eq,map_mul,map_neg,map_ofNat]
    unfold W
    simp only [derivative_sub,derivative_mul,derivative_ofNat]
    norm_num
    linear_combination 2*A*X*h₁-9*X*p*hL
  have ha : A.natDegree = 16 := h.da
  have hw : W.natDegree = 0 := by
    by_cases hz : W = 0
    · simp [hz]
    have he : W.natDegree ≤ 31 := small h hn hp hg
    have hd := (theta_degree (m := 9) (n := 4) (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree))
      hz (by omega)).2
    rw [ht] at hd
    have hl := (natDegree_C_mul_le (-9*L) (X*p)).trans natDegree_mul_le
    rw [natDegree_X] at hl
    omega
  let k := W.coeff 0
  have hk : W = C k := eq_C_of_natDegree_eq_zero hw
  have he : C L*p = -C k*derivative A := by
    rw [hk,theta_eq,map_mul,map_neg,map_ofNat,derivative_C] at ht
    norm_num at ht
    apply mul_left_cancel₀ (mul_ne_zero (show (9:K[X]) ≠ 0 by norm_num) X_ne_zero)
    linear_combination ht
  unfold W at hk
  have hs := (hv.scale (2*L)).sub ((NoResidue.differential (by omega : 2 ≤ A.natDegree)
    (X*B)).scale (-2*k))
  have h₀ : NoResidue (A^2) (C (2*k)*(A*B)) := by
    apply hs.congr
    refine ⟨0,?_⟩
    simp only [map_mul,map_neg,map_ofNat,derivative_mul,derivative_X]
    linear_combination C L*X*hk - X*B*he - C k*X*hL
  have hz : k = 0 := by
    by_contra h'
    exact (traces h hu hn).1 ((h₀.unscale (mul_ne_zero (by norm_num) h')).cancel (by omega))
  rw [hz,map_zero,neg_zero,zero_mul] at he
  have hₚ := (mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr hn)
  rw [hₚ,mul_zero,zero_sub,hz,map_zero,neg_eq_zero] at hk
  exact ⟨hₚ,(mul_eq_zero.mp hk).resolve_left
    (mul_ne_zero (by norm_num) (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)))⟩

/-- The resonant multiple of A² drops out of the first component.
The remaining coefficient is detected by the third terminal trace. -/
theorem second_zero (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0) (hn : L ≠ 0)
    (hp : p.natDegree ≤ 17) (hp₀ : X^2 ∣ p) (hq₀ : q.coeff 0 = 0)
    (h₂ : 2*p*derivative B-6*derivative p*B + 4*A*derivative q-4*derivative A*q = 0)
    (hv : NoResidue (A^2) (A*(X^2*q)-p*(X^2*B))) : p = 0 := by
  have hL := h.eqn
  norm_num at hL
  have ha : A.natDegree = 16 := h.da
  have hz := h.first 0 (by decide) (by decide)
  let W := 3*B*p-2*A*q
  have hw : X^2 ∣ W := by
    refine dvd_sub (dvd_mul_of_dvd_right hp₀ _) ?_
    rw [sq,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (X_dvd_iff.mpr hz) (X_dvd_iff.mpr hq₀)) _
  have ht : theta 2 1 A W = C (-2*L)*(X*p) := by
    rw [theta_eq,map_mul,map_neg,map_ofNat]
    unfold W
    simp only [derivative_sub,derivative_mul,derivative_ofNat]
    norm_num
    apply mul_left_cancel₀ (show (2:K[X]) ≠ 0 by norm_num)
    linear_combination A*X*h₂-4*X*p*hL
  obtain ⟨k,c,hk⟩ := integral_variation (by omega : 0 < A.natDegree) (by decide : 0 < 2)
    hz (by decide : 2 ≤ 2) hw (by
      rw [ht]
      apply (natDegree_C_mul_le ..).trans
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega)
  have he : C L*p = -C k*(X^2*derivative A-X*A) := by
    rw [hk,theta_eq,map_mul,map_neg,map_ofNat] at ht
    simp only [derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_X] at ht
    norm_num at ht
    simp only [map_ofNat] at ht
    apply mul_left_cancel₀ (mul_ne_zero (show (2:K[X]) ≠ 0 by norm_num) X_ne_zero)
    linear_combination ht
  unfold W at hk
  have hs := (hv.scale (2*L)).sub ((NoResidue.differential (by omega : 2 ≤ A.natDegree)
    (X^4*B)).scale (-2*k))
  have h₀ : NoResidue (A^2) (C (9*k)*(A*(X^3*B))) := by
    apply hs.congr
    refine ⟨C c*C L*X^2,?_⟩
    simp only [map_mul,map_neg,map_ofNat,derivative_mul,derivative_pow,derivative_X]
    norm_num
    simp only [map_ofNat]
    linear_combination C L*X^2*hk - X^2*B*he - C k*X^4*hL
  have hk₀ : k = 0 := by
    by_contra h'
    exact (traces h hu hn).2 ((h₀.unscale (mul_ne_zero (by norm_num) h')).cancel (by omega))
  rw [hk₀,map_zero,neg_zero,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr hn)

end J2.FourLights

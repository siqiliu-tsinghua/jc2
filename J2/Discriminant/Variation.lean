module

public import J2.GD.Positive.Theta
public import J2.TwoRoots.Variation

/-! # Low variations in the reciprocal quadratic model

The homogeneous Euler operator has one possible high resonance.
At weights one and two it is removed with A² and B respectively.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Discriminant
open GD

variable {K : Type*} [Field K] {A B T N p q W Z D H F I : Polynomial K}
  {J s u L c : K} {m k n : ℕ}

structure Angle (A B : Polynomial K) (J : K) : Prop where
  da : 0 < A.natDegree
  db : 3*A.natDegree = 2*B.natDegree
  za : A.coeff 0 = 0
  zb : B.coeff 0 = 0
  ne : J ≠ 0
  eqn : 2*A*derivative B-3*derivative A*B = C J*X

theorem Angle.na (h : Angle A B J) : A ≠ 0 := by
  intro e; have := h.da; simp [e] at this

theorem Angle.nb (h : Angle A B J) : B ≠ 0 := by
  intro e; have := h.da; have ht := h.db; rw [e,natDegree_zero] at ht; omega

theorem small (hh : N.natDegree ≤ 2) (hz : N.coeff 0 = 0) :
    ∃ a b : K, N = C a*X^2+C b*X := by
  obtain ⟨Z,hZ⟩ := X_dvd_iff.mpr hz
  by_cases h : Z = 0
  · exact ⟨0,0,by simp [hZ,h]⟩
  rw [hZ,natDegree_mul X_ne_zero h,natDegree_X] at hh
  refine ⟨Z.coeff 1,Z.coeff 0,?_⟩
  conv_lhs => rw [hZ,eq_X_add_C_of_natDegree_le_one (show Z.natDegree ≤ 1 by omega)]
  ring

variable [CharZero K]

theorem trim (ha : A ≠ 0) (ht : T ≠ 0) (he : m*A.natDegree = 2*T.natDegree)
    (hc : (theta m 2 A T).natDegree ≤ A.natDegree+2) (htz : T.coeff 0 = 0)
    (hn : (theta m 2 A N).natDegree ≤ A.natDegree+2) (hz : N.coeff 0 = 0) :
    ∃ a b c : K, N = C a*X^2+C b*X+C c*T := by
  have res {W : Polynomial K} (hw : (theta m 2 A W).natDegree ≤ A.natDegree+2)
      (hd : 2 < W.natDegree) : W.natDegree = T.natDegree := by
    have hw' : W ≠ 0 := by intro e; simp [e] at hd
    by_contra he'
    have := (theta_degree ha hw' (show m*A.natDegree ≠ 2*W.natDegree by omega)).2
    omega
  by_cases hl : N.natDegree ≤ 2
  · obtain ⟨a,b,h⟩ := small hl hz
    exact ⟨a,b,0,by simp [h]⟩
  have h := res hn (by omega)
  have hN : N ≠ 0 := by intro e; simp [e] at hl
  obtain ⟨c,hc'⟩ := lower_natDegree ht hN h.symm (by omega)
  have hd : (N-C c*T).natDegree ≤ 2 := by
    by_contra! hd
    suffices (N-C c*T).natDegree = T.natDegree by omega
    apply res _ hd
    rw [theta_sub,theta_scale]
    exact (natDegree_sub_le ..).trans (max_le hn ((natDegree_C_mul_le ..).trans hc))
  obtain ⟨a,b,hb⟩ := small hd (by simp [coeff_sub,htz,hz])
  exact ⟨a,b,c,sub_eq_iff_eq_add.mp hb⟩

def Linear (m : ℕ) (A B p q : Polynomial K) : Prop :=
  ((m:Polynomial K)-3)*p*derivative B-3*derivative p*B+
    2*A*derivative q-((m:Polynomial K)-2)*derivative A*q = 0

theorem Angle.parameter (h : Angle A B J) (hp : p.natDegree ≤ A.natDegree)
    (he : Linear m A B p q) (ht : T ≠ 0) (hd : m*A.natDegree = 2*T.natDegree)
    (hc : (theta m 2 A T).natDegree ≤ A.natDegree+2) (htz : T.coeff 0 = 0) :
    ∃ a b c : K, 2*A*q-3*B*p = C J*(C a*X^2+C b*X+C c*T) ∧
      theta m 2 A (C a*X^2+C b*X+C c*T) = (m:Polynomial K)*(X^2*p) := by
  let N := C J⁻¹*(2*A*q-3*B*p)
  have hn : 2*A*q-3*B*p = C J*N := by
    dsimp only [N]; rw [← mul_assoc,← map_mul,mul_inv_cancel₀ h.ne,map_one,one_mul]
  have hz : N.coeff 0 = 0 := by
    have za := h.za
    have zb := h.zb
    rw [coeff_zero_eq_eval_zero] at za zb
    simp [N,coeff_zero_eq_eval_zero,za,zb]
  have hx : theta m 2 A N = (m:Polynomial K)*(X^2*p) := by
    have hh := congrArg derivative hn
    simp only [map_sub,derivative_mul,derivative_ofNat,derivative_C] at hh
    rw [theta_eq]
    push_cast
    unfold Linear at he
    apply mul_left_cancel₀ (C_ne_zero.mpr h.ne)
    linear_combination -((m:Polynomial K)*X*derivative A)*hn+2*X*A*hh+
      ((m:Polynomial K)*X*p)*h.eqn-2*X*A*he
  have hh : (theta m 2 A N).natDegree ≤ A.natDegree+2 := by
    rw [hx,← map_natCast C,add_comm A.natDegree]
    exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_X_pow ..).le hp))
  obtain ⟨a,b,c,hN⟩ := trim h.na ht hd hc htz hh hz
  rw [hN] at hn hx
  exact ⟨a,b,c,hn,hx⟩

end J2.Discriminant

module

public import J2.Eightfold.Jets

/-! # The linear and quadratic parts after removing the prescribed jets -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Mother

variable {K : Type*} [Field K] [CharZero K] {F L W U V : K[X]}

def linearPart (F U V G A B : K[X]) :=
  G + ((11*derivative F*A-F*derivative A)*V-3*(F*A)*derivative V) +
      ((7*derivative F*U-F*derivative U)*B-3*(F*U)*derivative B)

def quadraticPart (F A B : K[X]) :=
  (5*derivative F*A-F*derivative A)*B-3*(F*A)*derivative B

theorem Frame.layers [IsAlgClosed K] {G : K[X]} (h : Frame F L W)
    (hf : F.natDegree = 3) (hu : U.natDegree ≤ 5) (hv : V.natDegree ≤ 5)
    (h₀ : F ∣ U*X^3-1) (h₁ : F ∣ jetSlope F U)
    (hg : clockOp F U V-13 = F^2*G) :
    ∃ A B : K[X], A.natDegree = 3 ∧ B.natDegree = 4 ∧
      linearPart F U V G A B + F^2*quadraticPart F A B = 0 := by
  obtain ⟨⟨A,ha⟩,⟨B,hb⟩⟩ := h.initial (U:=U) (V:=V) ⟨h₀,h₁,G,hg⟩
  have hn : F ≠ 0 := ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega)
  have hd {S D Z : K[X]} {n : ℕ} (hs : S.natDegree = n) (hz : Z.natDegree ≤ 5)
      (hi : 6 ≤ n) (he : S-Z = F^2*D) : 6+D.natDegree = n := by
    have he' : (F^2*D).natDegree = n := by
      rw [← he,natDegree_sub_eq_left_of_natDegree_lt (by omega),hs]
    have hd' : D ≠ 0 := fun hh => by rw [hh,mul_zero,natDegree_zero] at he'; omega
    rw [natDegree_mul (pow_ne_zero 2 hn) hd',natDegree_pow,hf] at he'
    exact he'
  refine ⟨A,B,by have := hd h.nine hu (by decide) ha;omega,
    by have := hd h.ten hv (by decide) hb;omega,?_⟩
  have hc := h.clock
  rw [sub_eq_iff_eq_add.mp ha,sub_eq_iff_eq_add.mp hb] at hc
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  simp only [clockOp,linearPart,quadraticPart,map_add,derivative_mul,derivative_pow,Nat.cast_ofNat,map_ofNat,
    show 2-1 = 1 by decide,pow_one] at hc hg ⊢
  linear_combination hc - hg

omit [CharZero K] in
theorem lowerLayer {F H S D Q : K[X]} (hd : F.natDegree = 3) (hs : S.natDegree ≤ 5)
    (he : H+F^2*Q = 0) (hr : H = S+F^2*D) : S = 0 := by
  refine eq_zero_of_dvd_of_natDegree_lt (show F^2 ∣ S from ⟨-(D+Q),?_⟩) ?_
  · linear_combination he-hr
  · rw [natDegree_pow,hd]; omega

omit [CharZero K] in
theorem layerScale (F U V G A B : K[X]) (d e : K) :
    linearPart F (C d*U) (C e*V) (C d*C e*G) (C d*A) (C e*B) +
      F^2*quadraticPart F (C d*A) (C e*B) =
    C d*C e*(linearPart F U V G A B + F^2*quadraticPart F A B) := by
  simp only [linearPart,quadraticPart,derivative_mul,derivative_C]
  ring

theorem Frame.scaled [IsAlgClosed K] {G : K[X]} {d e : K} (h : Frame F L W)
    (hf : F.natDegree = 3) (hu : U.natDegree ≤ 5) (hv : V.natDegree ≤ 5)
    (hd : d ≠ 0) (he : e ≠ 0)
    (h₀ : F ∣ U*X^3-C d) (h₁ : F ∣ jetSlope F U)
    (hg : clockOp F U V-13*C d*C e = F^2*G) :
    ∃ A B : K[X], A.natDegree = 3 ∧ B.natDegree = 4 ∧
      linearPart F U V G A B + F^2*quadraticPart F A B = 0 := by
  have hi {a : K} (ha : a ≠ 0) : (C a*C a⁻¹ : K[X]) = 1 := by
    rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  have hr : (C d*C e*(C d⁻¹*C e⁻¹) : K[X]) = 1 := by
    rw [mul_mul_mul_comm,hi hd,hi he,mul_one]
  have ha : F ∣ C d⁻¹*U*X^3-1 := by
    convert dvd_mul_of_dvd_right h₀ (C d⁻¹) using 1
    linear_combination hi hd
  have hb : F ∣ jetSlope F (C d⁻¹*U) := by
    convert dvd_mul_of_dvd_right h₁ (C d⁻¹) using 1
    simp only [jetSlope,derivative_mul,derivative_C];ring
  have hc : clockOp F (C d⁻¹*U) (C e⁻¹*V)-13 = F^2*(C d⁻¹*C e⁻¹*G) := by
    simp only [clockOp,derivative_mul,derivative_C] at hg ⊢
    linear_combination C d⁻¹*C e⁻¹*hg + 13*hr
  obtain ⟨A,B,hA,hB,hq⟩ := h.layers hf
    (by rw [natDegree_C_mul (inv_ne_zero hd)]; exact hu)
    (by rw [natDegree_C_mul (inv_ne_zero he)]; exact hv) ha hb hc
  refine ⟨C d*A,C e*B,by rw [natDegree_C_mul hd,hA],by rw [natDegree_C_mul he,hB],?_⟩
  have hs := layerScale F (C d⁻¹*U) (C e⁻¹*V) (C d⁻¹*C e⁻¹*G) A B d e
  rw [hq,mul_zero,← mul_assoc,hi hd,one_mul,← mul_assoc,hi he,one_mul,← mul_assoc,hr,one_mul] at hs
  exact hs

end J2.Eightfold

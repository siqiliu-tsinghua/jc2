module

public import J2.ThreeEightyFour.WheelSplit
import J2.TwoRoots.Bracket

/-! # The common correction through degree eleven -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem correction {F : ℕ → Plane K → Plane K → Plane K} (h : Expansion 3 4 F)
    (P Q : Plane K) :
    ∃ a : K, x K^12 ∣ Q^3-P^4-MvPolynomial.C a*(x K^6*(P*Q^2))-F 6 P Q := by
  induction h with
  | base => exact ⟨0,by simp⟩
  | @sub F u v k _ hk he α ih =>
    obtain ⟨a,ha⟩ := ih
    by_cases ht : k = 1
    · obtain ⟨rfl,rfl,rfl⟩ : k = 1 ∧ u = 1 ∧ v = 2 := by omega
      refine ⟨a+α,?_⟩
      rw [map_add]
      convert ha using 1
      ring
    refine ⟨a,?_⟩
    rw [← sub_add]
    exact dvd_add ha (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (by omega : 12 ≤ k*6)) _) _)

def corrected (a : K) (P Q : Plane K) := Q-MvPolynomial.C a*(x K^6*P)

theorem Stage.correct (h : Stage P Q f L J) :
    ∃ a : K, x K^12 ∣ corrected a P Q^3-P^4 := by
  obtain ⟨F,g,hf,hg,_⟩ := h.inner.1.witness
  obtain ⟨a,ha⟩ := correction hf P Q
  have hh : x K^12 ∣ F 6 P Q := by
    obtain ⟨T,ht,_⟩ := hg.eq
    rw [ht]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 12 ≤ 32)) _
  obtain ⟨U,hu⟩ := (dvd_sub_left hh).mp ha
  let b := a/3
  have he : (MvPolynomial.C a : Plane K) = 3*MvPolynomial.C b := by
    rw [show a = 3*b by unfold b;field_simp,map_mul,map_ofNat]
  rw [he] at hu
  refine ⟨b,U+3*MvPolynomial.C b^2*Q*P^2-x K^6*MvPolynomial.C b^3*P^3,?_⟩
  unfold corrected
  linear_combination hu

omit [CharZero K] [IsAlgClosed K] in
theorem tangent {W : Plane K} (hd : x K^2 ∣ W^3-P^4)
    (hp : border P = f^3) (hq : border W = f^4) (hn : f ≠ 0) :
    3*coeffX W 1 = 4*f*coeffX P 1 := by
  have he := coeffX_vanish hd (by decide : 1 < 2)
  rw [coeffX_sub,← border_dx,← border_dx,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_pow,
    map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_natCast,map_natCast,
    hp,hq,border_dx,border_dx] at he
  norm_num at he
  apply mul_left_cancel₀ (pow_ne_zero 8 hn)
  linear_combination he

theorem Stage.tangent (h : Stage P Q f L J) : 3*coeffX Q 1 = 4*f*coeffX P 1 := by
  obtain ⟨a,ha⟩ := h.correct
  have hg : x K^6 ∣ Q-corrected a P Q := by
    rw [corrected,sub_sub_cancel]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h₀ := coeffX_eq hg (by decide : 0 < 6)
  rw [coeffX_zero,coeffX_zero] at h₀
  rw [coeffX_eq hg (by decide : 1 < 6)]
  exact Wheel.tangent ((pow_dvd_pow _ (by decide : 2 ≤ 12)).trans ha)
    h.first (h₀.symm.trans h.second) h.monic.ne_zero

end J2.ThreeEightyFour.Wheel

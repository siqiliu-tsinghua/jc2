module

public import J2.Five400.Atlas

/-! # The first two rows of a weighted test at a terminal chart -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


open FourClusters (atCurve atCurve_border)
open MvPolynomial (pderiv)
open GD (Agree)

variable {M : Plane K → K[X]}


variable {o : Fin 5 → Point K} {b₀ : Point K}
    {ζ μ η : Fin 5 → K[X]} {ξ : Fin 5 → K}

omit [CharZero K] [IsAlgClosed K]

@[simp] theorem pull_x (p : K[X]) : pull p (x K) = x K := subst_x ..
@[simp] theorem pull_y (p : K[X]) : pull p (y K) = x K^6*y K+along p := subst_y ..
@[simp] theorem pull_along (p q : K[X]) : pull p (along q) = along q := subst_along ..

theorem taylor (p : K[X]) (G : Plane K) :
    ∃ T, pull p G = along (atCurve p G)+x K^6*(along (atCurve p (pderiv 1 G))*y K)+
      x K^12*(y K^2*T) := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp [pull]⟩
  | add G H ih jh =>
    obtain ⟨R,hr⟩ := ih
    obtain ⟨T,ht⟩ := jh
    exact ⟨R+T,by rw [map_add,hr,ht,map_add,map_add,map_add,map_add,map_add]; ring⟩
  | mul_X G i ih =>
    obtain ⟨T,ht⟩ := ih
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change ∃ T, pull p (G*x K) = along (atCurve p (G*x K))+
        x K^6*(along (atCurve p (pderiv 1 (G*x K)))*y K)+x K^12*(y K^2*T)
      refine ⟨T*x K,?_⟩
      rw [map_mul,pull_x,ht]
      simp [x]
      ring
    change ∃ T, pull p (G*y K) = along (atCurve p (G*y K))+
      x K^6*(along (atCurve p (pderiv 1 (G*y K)))*y K)+x K^12*(y K^2*T)
    refine ⟨along (atCurve p (pderiv 1 G))+T*(x K^6*y K+along p),?_⟩
    rw [map_mul,pull_y,ht,map_mul,FourClusters.atCurve_y,map_mul]
    simp [y]
    ring

theorem pull_const (p : K[X]) (G : Plane K) : x K^6 ∣ pull p G - along (atCurve p G) := by
  obtain ⟨T,hT⟩ := taylor p G
  rw [hT,add_sub_right_comm,add_sub_cancel_left]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _)

theorem Measure.constant_order (h : Measure U V 9 64 M) (p : K[X]) (G : Plane K) :
    Agree 6 (M (pull p G)) (atCurve p G*M 1) := by
  rw [← h.scalar,mul_one]
  exact h.agree (pull_const p G)

theorem Measure.linear_order (h : Measure U V 9 64 M) (p : K[X]) (G : Plane K) :
    Agree 12 (M (pull p G)) (atCurve p G*M 1+X^6*(atCurve p (pderiv 1 G)*M (y K))) := by
  obtain ⟨T,ht⟩ := taylor p G
  rw [ht,h.add,h.add,h.pad,h.pad,h.scalar,← h.scalar _ 1,mul_one]
  unfold Agree
  rw [add_sub_cancel_left]
  exact dvd_mul_right _ _
end J2.Five400

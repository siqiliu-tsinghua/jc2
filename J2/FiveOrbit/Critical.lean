module

public import J2.FiveOrbit.Angle
public import J2.GD.Positive.Rotation

/-! # Vanishing of the only possible discrepancy at order five -/

@[expose] public section
noncomputable section
namespace J2.FiveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}
variable {k r s : ℕ}

variable {A R : K[X]}

theorem negligible (hd : A.natDegree = 9)
    (hg : ∀ j ≤ 9, ¬ 4 ∣ 9-j → A.coeff j = 0)
    (he : ∀ j, 27 < 10+j → (X^9*A^2).coeff j = (R^3).coeff j) :
    (X^9*A^2).coeff 17 - (R^3).coeff 17 = 0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (by decide : 0 < 2)
  have h₄ : r^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,hr]; norm_num
  have h₁₀ : r^10 = -1 := by rw [show 10 = 2*5 from rfl,pow_mul,hr]; norm_num
  have ha : A.scaleRoots r = A := GD.rotation_fixed (by rwa [hd]) h₄
  have hx : (X^9 : K[X]).scaleRoots r = X^9 := by
    apply GD.rotation_fixed _ h₄
    rw [natDegree_X_pow]
    intro i _ hi
    rw [coeff_X_pow,ite_eq_right (by omega)]
  have hn : A ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hd; omega
  have hD : (X^9*A^2).natDegree = 3*9 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hn),natDegree_X_pow,
      natDegree_pow,hd]
  have ht : (X^9*A^2).scaleRoots r = X^9*A^2 := by
    rw [mul_scaleRoots_of_noZeroDivisors,hx,pow_scaleRoots_of_isReduced,ha]
  obtain ⟨hd',ht'⟩ := GD.power_rotation (g := R) (by decide) (by decide) hD ht
    (fun j hj => he j (by omega))
  have hv (B : K[X]) (h : B.scaleRoots r = B) (d : B.natDegree = 27) : B.coeff 17 = 0 := by
    have hh := congrArg (fun p : K[X] => p.coeff 17) h
    change (B.scaleRoots r).coeff 17 = B.coeff 17 at hh
    rw [coeff_scaleRoots,d,show 27-17 = 10 from rfl,h₁₀] at hh
    linear_combination -hh/2
  rw [hv _ ht hD,hv _ ht' hd',sub_self]

namespace Stage
variable (h : Stage P Q f J)
include h

theorem fourfold (hd : x K^4 ∣ y K^6*P-T^3) :
    ∀ j ≤ 9, ¬ 4 ∣ 9-j → (initialCol P 1 2 9).coeff j = 0 := by
  obtain ⟨t,_,_,_,hv,w⟩ := h.central
  obtain ⟨W,hW⟩ := hd
  rw [← pow_one P] at hW
  obtain ⟨R,hr,hg,he,_⟩ := Approx.terminal_rows (n := 3) (m := 5)
    (h.start.ypow_mul 6 1) (t.first.ypow_mul 6 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hW
  apply gaps w hv hr hg
  intro j hj
  have hh := he j (by omega)
  change (initialCol _ 1 2 (6+1*(3*3))).coeff _ = _ at hh
  rw [t.first.initial_ypow_mul,pow_one] at hh
  exact hh

theorem critical (hd : x K^4 ∣ y K^6*P-T^3) (hr : PowerRow 3 (y K^9*P^2) 5 g) :
    g.coeff 17 = 0 := by
  obtain ⟨t,_,_,_,_,w⟩ := h.central
  obtain ⟨S,W,hS,rfl⟩ := hr.repr
  obtain ⟨R,_,_,he,hl⟩ := Approx.terminal_rows (n := 3) (m := 9)
    (h.start.ypow_mul 9 2) (t.first.ypow_mul 9 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hS
  have hw : initialCol (y K^9*P^2) 1 2 (3*9) = X^9*(initialCol P 1 2 9)^2 :=
    t.first.initial_ypow_mul 9 2
  rw [hw] at he hl
  rw [← hl _ (by decide)]
  exact negligible w.da (h.fourfold hd) (fun j hj => he j (by omega))

end Stage

theorem Input.second_lift {L' : K[X]} (h : Input P Q H f L J a b)
    (hs : Stage (inner P) (outer Q) L' v) :
    ∃ T, x K^6 ∣ y K^9*(inner P)^2-T^3 := by
  obtain ⟨W,hW⟩ := h.first_lift hs
  apply h.through (k := 3) (j := 2) (l := 30) hs (by decide) (by decide) (by decide)
    (by intros; omega)
  intro i g hr hd hgrid
  by_contra! hi
  obtain ⟨rfl,he⟩ := hs.size_two hr hi (by omega) hgrid
  apply coeff_natTrailingDegree_ne_zero.mpr hr.nz
  rw [he]
  exact hs.critical hW hr

end J2.FiveOrbit

module

public import J2.Orbit363.Alignment
public import J2.Approx.TwoPoint

/-! # The first row of the cubic approximation -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



def rim (b : K) := X^2*(X+C b)

theorem rim_ne (b : K) : rim b ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_add_C_ne_zero _)

theorem rim_deg (b : K) : (rim b).natDegree = 3 := by
  rw [rim,natDegree_mul (pow_ne_zero _ X_ne_zero) (X_add_C_ne_zero _),
    natDegree_X_pow,natDegree_X_add_C]

structure Roots (P : Plane K) (b : K) : Prop where
  zero : (border P).rootMultiplicity 0 = 44
  ne : b ≠ 0
  nonzero : (border P).rootMultiplicity (-b) = 22

theorem Roots.rim (h : Roots P b) (hp : MonicY P 66) : border P = (rim b)^22 := by
  have hm : (Orbit363.rim b).Monic := (monic_X.pow 2).mul (monic_X_add_C _)
  refine eq_of_monic_of_dvd_of_natDegree_le (hm.pow _) hp.border_monic ?_
    (by rw [hp.border_degree,natDegree_pow,rim_deg])
  rw [Orbit363.rim,mul_pow,← pow_mul]
  exact Approx.two_divisors h.ne (by rw [← row_order_zero,h.zero]) h.nonzero.ge

theorem Roots.either (h : Roots P b) (hp : MonicY P 66)
    (hz : (border P).rootMultiplicity z = m) (hm : 0 < m) :
    (z = 0 ∧ m = 44) ∨ (z = -b ∧ m = 22) := by
  by_cases hh : z = 0
  · exact .inl ⟨hh,hz.symm.trans (by rw [hh,h.zero])⟩
  suffices he : z = -b from .inr ⟨he,hz.symm.trans (by rw [he,h.nonzero])⟩
  by_contra he
  have hv : (border P).eval z ≠ 0 := by simp [h.rim hp,Orbit363.rim,hh,add_eq_zero_iff_eq_neg,he]
  rw [rootMultiplicity_eq_zero hv] at hz
  omega

variable [CharZero K] [IsAlgClosed K]

theorem rim_error (h : Sheet P Q R f J) (g : Roots (Sheet.back P) b)
    (e : PowerRow 22 (Sheet.back P) 4 A) : rim b^21 ∣ A := by
  rw [rim,mul_pow,← pow_mul]
  apply Approx.two_divisors g.ne
  · have hu := (e.at_center 0).initial_order (b := 1) (by decide) (by decide : 0 < 2)
      (h.start g.zero) (h.first_width g.zero (by decide) (k := 2) rfl) (by decide)
    rw [map_zero,add_zero,comp_X] at hu
    omega
  have hu := (e.at_center (-b)).initial_order (b := 1) (by decide) (by decide : 0 < 1)
    (h.start g.nonzero) (h.first_width g.nonzero (by decide) (k := 4) rfl) (by decide)
  rw [← rootMultiplicity_eq_natTrailingDegree] at hu
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem reverse_level (h : Sheet P Q R f J) : Level (dir 1 3) (Sheet.back P) 66 := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_hit hd
  have hb : wt (dir 1 3) e ≤ 198 := h.table.first _ he
  change wt (dir 1 3) (idx (198-wt (dir 1 3) e).toNat (e 1)) ≤ 198
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr hb),wt_dir]
  omega

end J2.Orbit363

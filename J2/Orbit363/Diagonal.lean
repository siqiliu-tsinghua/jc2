module

public import J2.Orbit363.Tests
public import J2.Orbit363.Choice
public import J2.TwoHundred.Seven.Reverse
public import J2.Good.Dilation

/-! # The odd cubic on the diagonal and the reverse width -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}
variable [CharZero K] [IsAlgClosed K]

namespace Sheet
variable (h : Sheet P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem diagonal_grid (hp : Level (dir 1 1) P 66) :
    Grid (invert 1 66 P) 0 2 0 := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_hit hd
  have hl : Bound (dir 1 ↑(1:ℕ)) P (↑(66:ℕ)*↑(1:ℕ)) := hp
  rw [idx_left,Int.toNat_of_nonneg (sub_nonneg.mpr (hl _ he)),wt_dir]
  have hh := h.gridP _ he
  norm_num at hh ⊢
  omega

theorem diagonal_width (hp : Level (dir 1 1) P 66) :
    DoubleTests.Width (invert 1 66 P) 44 := by
  obtain ⟨ht,_,_⟩ := h.table.monic.diagonal hp
  intro w k hk hw
  have hh : border (invert 1 66 P) = faceCol (dir 1 1) 66 P :=
    hp.border_reindex 1
  rw [hh] at hw
  obtain ⟨l,rfl⟩ := hw ▸ h.orders.orders (by decide) (by decide) (by decide) ht w
  apply DoubleTests.scale (E := 22) (d := 2) (k := l)
  exact Arc.cyclic_at (E := 22) (M := 66) (k := l) (d := 2) (F := 33) (τ := 1) h.tall (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.equation h.jn (by decide) ht (by decide) (by decide) (h.diagonal_grid hp)
    (by decide) rfl (by intro i h₁ h₂; norm_num at h₁ h₂; omega) hw (Nat.pos_of_mul_pos_left hk)

theorem diagonal_odd (hp : Level (dir 1 1) P 66) :
    ∃ a : K, border (invert 1 66 P) = (X^3+C a*X)^22 := by
  obtain ⟨ht,hm,hd⟩ := h.table.monic.diagonal hp
  have hh : border (invert 1 66 P) = faceCol (dir 1 1) 66 P := hp.border_reindex 1
  rw [hh]
  obtain ⟨g,hg,he⟩ := monic_pow_of_orders hm (n := 22) (by decide)
    (h.orders.orders (by decide) (by decide) (by decide) ht)
  have dh : g.natDegree = 3 := by rw [he,natDegree_pow] at hd; omega
  have h₃ : g.coeff 3 = 1 := by rw [← dh,coeff_natDegree,hg.leadingCoeff]
  have hneg : -(Good.dilate (-1) g) = g := by
    have dn : (-(Good.dilate (-1) g)).natDegree = 3 := by
      simp [Good.dilate,natDegree_comp,dh]
    have hn : (-(Good.dilate (-1) g)).Monic := by
      rw [Monic,← coeff_natDegree,dn,coeff_neg,Good.coeff_dilate,h₃]; norm_num
    refine eq_of_monic_of_dvd_of_natDegree_le hg hn ?_ (by omega)
    have hx : (-(Good.dilate (-1) g))^22 = g^22 := by
      rw [Even.neg_pow (by decide : Even 22),← map_pow,← he]
      ext i
      rw [Good.coeff_dilate]
      by_cases hz : (faceCol (dir 1 1) 66 P).coeff i = 0
      · simp [hz]
      obtain ⟨e,hf,hi⟩ := profile_hit (i := 1) hz
      obtain ⟨he,hw⟩ := mem_face_iff.mp hf
      have hy := h.gridP _ he
      rw [wt_dir,hi] at hw
      rw [hi] at hy
      norm_num at hw hy
      rw [Even.neg_pow (show Even i by rw [Nat.even_iff]; omega),one_pow]
      simp
    apply GD.dvd_of_orders hg.ne_zero
    intro w
    have hv : ((-(Good.dilate (-1) g))^22).rootMultiplicity w = (g^22).rootMultiplicity w := by rw [hx]
    rw [order_pow hn.ne_zero,order_pow hg.ne_zero] at hv
    omega
  have hl (i : ℕ) (hi : i = 0 ∨ i = 2) : g.coeff i = 0 := by
    have he' := congrArg (fun p : K[X] => p.coeff i) hneg
    simp only [coeff_neg,Good.coeff_dilate] at he'
    rcases hi with rfl|rfl <;> norm_num at he' <;> linear_combination -he'/2
  refine ⟨g.coeff 1,he.trans (congrArg (·^22) ?_)⟩
  conv_lhs => rw [g.as_sum_range_C_mul_X_pow,dh]
  simp [Finset.sum_range_succ,h₃,hl 2 (.inr rfl),hl 0 (.inl rfl)]
  ring

end Sheet

end J2.Orbit363

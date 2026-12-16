module

public import J2.RatioMoment.Control
public import J2.MomentOrder.Target

/-! # A common test budget for monic tables and horizontal crossings -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder Moment

variable {K : Type*} [Field K] {P Q R : Plane K} {m n p q γ E F E' F' : ℕ} {c : ℤ}

theorem toRatio (h : RationalSource P Q E F c) : Ratio P Q E F c := by
  obtain ⟨U,p,D,hp,hP,hD,V,d,n,hv,hf,hh⟩ := h
  refine ⟨U,p,D,hp,hP,hD,V,d,n,hv,hf,?_⟩
  obtain ⟨u,hu⟩ := hh
  rw [Order,hu]
  exact dvd_mul_left _ _

theorem of_table [CharZero K] [IsAlgClosed K] (t : Table P Q R m n γ) (hm : 0 < m)
    (hγ : 0 < γ) (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (he : E+E' = m*γ) (hf : F+F' = n*γ) (hc' : (γ-c)*m ≤ E')
    (hp : 0 < p) (q : ℕ) :
    Control (P^p) (Q^q) (p*m) (p*E) (F*q) := by
  refine ⟨Nat.mul_pos hp hm,(t.monic.pow p).border_monic,(t.monic.pow p).border_degree,?_⟩
  intro N i d hi hq hh
  rw [← vertical_X,← map_pow]
  exact ratio_test t hm hγ hs hc he hf hc' hp hi (natDegree_X_pow d) (monic_X_pow d) hh hq

end J2.RatioMoment

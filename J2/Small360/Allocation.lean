module

public import J2.RationalMinors.Extreme
public import J2.Minors.Allocation

/-! # Integral allocation of rows when the finite pole bound is attained -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

open RationalMinors Minors

theorem finite_share {a b : ℤ} (h : Rows P Q 40 9 A M)
    (hy : Bound (axis 1) P (↑(40:ℕ))) (hj : Keller P Q)
    (hp : Bound (dir a b) P E) (ha : a < 0) (he : 10*a+40*b = E)
    (ht : (slice P 40).coeff 10 ≠ 0) (hd : A*slice P 40 ≠ 0)
    (hk : k ≤ 10) (hn : (principal M k).det ≠ 0)
    (ho : 4*(principal M k).det.rootMultiplicity 0+k*k ≤ 4*k*(A*slice P 40).rootMultiplicity 0)
    (hE : 0 < E) (z : K) :
    40 ∣ k*(faceCol (dir a b) E P).rootMultiplicity z := by
  have he' : (↑(10:ℕ):ℤ)*a+↑(40:ℕ)*b = E := he
  obtain ⟨F,hq,hs⟩ := (RationalMinors.linear hj).chart hp he' ht
  have hI : ∀ i : Fin k, i.val ≤ 9 := fun i => by omega
  obtain ⟨t,A',L,t',hD,hR⟩ := h.chart (by decide) hp hq hI hI
  rw [cost_val] at hR
  have hd' := lowest hd 0
  have hn' := (lowest hn 0).1
  rw [map_zero,add_zero,comp_X] at hd' hn'
  obtain ⟨hu,hv⟩ := hD.trailing ha.ne hd'.1 (by
    intro i hi
    apply mul_le_mul_of_nonpos_right _ ha.le
    have := hd'.2 _ hi
    omega)
  obtain ⟨i,hi,hw⟩ := hR.hit ha.ne hn'
  obtain ⟨B,U,j,tU,hb,hj,hl⟩ := t'.local_coeff (reindex_y _ hy) (by decide)
    (hp.dir_top ha.ne he' ht) hu hI hI hw (i+(k+2*9+1)*E+1)
  have hq' := tU.allocation hs (by omega) (by omega) hI hI hj hE (by
    have hh := mul_le_mul_of_nonneg_left
      (show 4*((principal M k).det.rootMultiplicity 0:ℤ)+k*k ≤
        4*k*(↑((A*slice P 40).rootMultiplicity 0):ℤ) by exact_mod_cast ho)
      (neg_nonneg.mpr ha.le)
    zify at hl
    linear_combination 40*hl + 40*hi - 40*(k:ℤ)*hv + 10*hh + (k:ℤ)^2*he) z
  rw [hp.border_reindex] at hb
  change 40 ∣ k*(profile 1 (face (dir a b) E P)).rootMultiplicity z
  obtain ⟨_,hU,_⟩ := tU 0 (by decide)
  rw [hb,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr (hp.dir_top ha.ne he' ht))
    hU.monic.border_ne),rootMultiplicity_C,zero_add]
  exact hq'

end J2.Small360

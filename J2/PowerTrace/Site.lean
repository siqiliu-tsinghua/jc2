module

public import J2.PowerTrace.Budget
public import J2.PairColumns.Combine

/-! # Reading individual weighted tests at an arbitrary horizontal root -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V T : Plane K} {z : K}
    {i j m N d u v e : ℕ}

/-- A horizontal moment which vanishes identically can be read at every
translated site, with its value and precision independent of the site. -/
theorem PairColumns.read_at
    (h : PairColumns.Series (translateX z P) (translateX z Q) U V m u v e)
    (hr : NullResidue P (y K^j*Q) m) (hv : 0 < v)
    (hd : slice P m ≠ 0) (hi : i < N) : AtIndex U (y K^j*V) m N i 0 := by
  obtain ⟨A,R,hA,hr,he⟩ := hr
  obtain ⟨_,W,hp,hg⟩ := PairColumns.translated h hr (by omega : 0 < N)
  rw [he,zero_comp,map_zero] at hg
  have hc := PairColumns.zero hg ((expand_ne_zero hv).mpr
    (mt comp_X_add_C_eq_zero_iff.mp (mul_ne_zero hA hd)))
  exact ⟨_,W,hp,by rw [← slice_coeff]; exact X_pow_dvd_iff.mp hc i hi⟩

namespace MomentOrder

open scoped Classical

theorem isolate_one [CharZero K] [IsAlgClosed K] (hm : 0 < m) (hi : i < N)
    (hb : (border P).Monic) (hd : (border P).natDegree = m)
    (hc : ∀ t ∈ (border P).roots.toFinset, ∀ q w, (t = z → d ≤ q) →
      Value (center t P) (y K^q*center t Q) ((border P).rootMultiplicity t) N i w → w = 0)
    (hw : ∀ p < d, AtIndex P (y K^p*Q) m N i 0) : Quiet P Q N i := by
  refine isolate hm hi hb hd (μ := fun t => if t = z then d else 0) ?_ ?_ hw
  · rw [Finset.sum_ite_eq']
    split <;> omega
  intro t ht q w hh
  exact hc t ht q w (by rintro rfl; simpa using hh)

theorem Quiet.entry [CharZero K] [IsAlgClosed K] {B W : Plane K}
    (h : Quiet P Q N i) (hm : 0 < m) (hi : i < N)
    (hb : (border P).Monic) (hd : (border P).natDegree = m)
    (hw : Piece P (y K^j*Q) B W m N) : (slice W (m-1)).coeff i = 0 := by
  rw [slice_coeff]
  refine h.global (g := X^j) hm hi hb hd ?_
  rw [map_pow,vertical_X]
  exact ⟨_,_,hw,rfl⟩

end MomentOrder

end J2

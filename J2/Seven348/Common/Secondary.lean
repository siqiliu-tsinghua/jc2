module

public import J2.Seven348.Common.Concentrate

/-! # The second split in each candidate direction -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z r J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}
open Minors Hankel

/-- At the second split of the diagonal group the retained minor must be at
equality. Each row count would have to be divisible by five. -/
theorem second40 (t : Minors.Table P Q R 40 20000 2 M)
    (hs : Moment.Ratio P Q 40 348 c) (hc : c ≤ 0)
    (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (he : border R = X^40)
    (hI : ∀ r, I r ≤ 2) (hH : ∀ r, H r ≤ 2)
    (ha : (block M I H).det.coeff i ≠ 0) (hi : i ≤ 308*n+n*n)
    (hw : Bound (inward 1 2) P (-40))
    (hz : 0 < (faceCol (inward 1 2) (-40) P).rootMultiplicity z)
    (hz' : (faceCol (inward 1 2) (-40) P).rootMultiplicity z < 40)
    (hd : 8 ∣ (faceCol (inward 1 2) (-40) P).rootMultiplicity z) : False := by
  have h := t.allocation_at (a := 1) (b := 2) (by decide) he hs (by omega)
    (by rcases hn with rfl|rfl|rfl <;> norm_num at hi ⊢ <;> omega) hI hH ha
    (by rcases hn with rfl|rfl|rfl <;> norm_num at hi ⊢ <;> omega)
    (by decide) (by decide) (by decide) hw z
  change 40 ∣ n*(faceCol (inward 1 2) (-40) P).rootMultiplicity z at h
  rcases hn with rfl|rfl|rfl <;> omega

/-- At the split of the group of size thirty-two, every new group has
mass at most eight. Even one extra unit of order does not suffice. -/
theorem second32 (t : Minors.Table P Q R 32 20000 2 M)
    (hs : Moment.Ratio P Q 32 696 c) (hc : c ≤ 0)
    (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (he : border R = X^32)
    (hI : ∀ r, I r ≤ 2) (hH : ∀ r, H r ≤ 2)
    (ha : (block M I H).det.coeff i ≠ 0) (hi : i ≤ 664*n+n*n+1)
    (hw : Bound (inward 1 3) P (-32))
    (h0 : faceCol (inward 1 3) (-32) P ≠ 0)
    (hz : ∀ z, (faceCol (inward 1 3) (-32) P).rootMultiplicity z ≤ 8) : False := by
  obtain ⟨_,tr,_⟩ := t 0 (by decide)
  have hp := tr.starts (by decide) he (by decide)
  have hs' := hs.change hp (a := 1) (b := 3) (by decide) (by omega) (by decide) hw
  change Moment.Ratio (reindex (inward 1 3) (-32) 1 P) (zoom 1 3 Q) 64 2088 (3*c-1) at hs'
  obtain ⟨L,t',hL⟩ := t.zoom (a := 1) (b := 3) (n := 20000)
    (by decide) he (by decide) (by decide) hw (by decide)
  obtain ⟨j,hj,hj'⟩ := moved hL hI hH (by decide) ha
  have hpre : j+(n+2*2+1)*64 < 20000 := by
    rcases hn with rfl|rfl|rfl <;> norm_num at hi hj ⊢ <;> omega
  have hne : border (reindex (inward 1 3) (-32) 1 P) ≠ 0 := by
    rwa [hw.border_reindex]
  have hu (z : K) : (border (reindex (inward 1 3) (-32) 1 R)).rootMultiplicity z ≤ 8 := by
    have hh := comparison t' (by decide) hne z
    change (border (reindex (inward 1 3) (-32) 1 R)).rootMultiplicity z ≤
      (border (reindex (inward 1 3) (-32) 1 P)).rootMultiplicity z at hh
    rw [hw.border_reindex] at hh
    exact hh.trans (hz z)
  have hv := small 32 t' hu (by decide) hs' (by omega) hpre hI hH hj'
  have hg := gaps ha
  rcases hn with rfl|rfl|rfl <;> norm_num at hi hj hv hg <;> omega

end J2.Seven348.Common

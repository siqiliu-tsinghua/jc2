module

public import J2.RationalMinors.Centered

/-! # A bound on the first nonzero coefficient in each principal minor -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] {P Q B D : Plane K} {M L : ℕ → K[X]} {f g : K[X]}
    {m N d h i j : ℕ} {z : K}

variable {k p q e w n b : ℕ}

/-- With horizontal order w and slope k, a principal determinant either vanishes
to the whole available precision or starts within the finite pole budget. -/
def Cap (m w k e N d : ℕ) (L : ℕ → K[X]) : Prop :=
  ∀ {h i n : ℕ}, 0 < h → h ≤ d+1 → i < N → h*e+h*h*k ≤ n+i → n*m < h*h*w →
    X^i ∣ (principal L h).det → (principal L h).det.coeff i = 0

theorem Cap.centered (hc : Cap m w k e N d M) (t : Minors.Table P Q B m N d M)
    (u : Minors.Table (center z P) (center z Q) (center z B) m N d L) (hm : 0 < m) :
    Cap m w k e N d L := by
  rintro (_|h) i n hh hs hi he hn hv
  · omega
  apply (centered_zero t u hm (by omega) hi).mp
  apply hc hh hs hi he hn
  exact X_pow_dvd_iff.mpr fun j hj =>
    (centered_zero t u hm (by omega) (hj.trans hi)).mpr (X_pow_dvd_iff.mp hv _ hj)

variable [CharZero K] [IsAlgClosed K]

theorem cap_mixed (hj : Mixed P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hp : Bound (dir (-1) k) P p) (hq : Bound (dir (-1) k) Q q)
    (ht : (slice (reindex (dir (-1) k) p 1 P) m).eval 0 = 1)
    (hu : slice P m ≠ 0) (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 1) P b) (hb : k*m+m = b)
    (hl : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m)
    (hw' : (slice P m).rootMultiplicity 0 = w) (he : p+e = q)
    (t : Minors.Table (reindex (dir (-1) k) p 1 P) (reindex (dir (-1) k) q 1 Q)
      B m N d L) (ht' : border B = border (reindex (dir (-1) k) p 1 P)) :
    Cap m w k e N d L := by
  intro h i n _ hs hi ha hn hv
  by_contra hne
  obtain ⟨A,M,hA,hh⟩ := rows (Q := Q) hy hm hu d
  have hd := mul_ne_zero hA hu
  obtain ⟨hn',ho⟩ := hh.origin hy hm hp hq ht hd (h := h) (n := N) (l := i) hs (by
    intro B' L' u hu'
    have eq (j : ℕ) (hj : j < N) := principal_congr t u (ht'.trans hu'.symm) hs hj
    exact ⟨X_pow_dvd_iff.mpr fun j hj =>
      (eq j (hj.trans hi)).symm.trans (X_pow_dvd_iff.mp hv j hj), (eq i hi).symm.trans_ne hne⟩)
  have hb' : (k:ℤ)*m+m*1 = b := by exact_mod_cast (by simpa using hb : k*m+m*1 = b)
  have hr : (q:ℤ)-p = e := by omega
  rw [hr] at ho
  have hlim := hh.budget_mixed hj hy hm hd hs hn' hk hk' hw hb' hl (n := n) (by
    zify at ha ⊢
    linarith only [ho,ha])
  rw [hw'] at hlim
  exact hn.not_ge hlim

theorem cap_powered (hj : Powered P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hp : Bound (dir (-1) k) P p) (hq : Bound (dir (-1) k) Q q)
    (ht : (slice (reindex (dir (-1) k) p 1 P) m).eval 0 = 1)
    (hu : slice P m ≠ 0) (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 1) P b) (hb : k*m+m = b)
    (hl : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m)
    (hw' : (slice P m).rootMultiplicity 0 = w) (he : p+e = q)
    (t : Minors.Table (reindex (dir (-1) k) p 1 P) (reindex (dir (-1) k) q 1 Q)
      B m N d L) (ht' : border B = border (reindex (dir (-1) k) p 1 P)) :
    Cap m w k e N d L :=
  cap_mixed hj.mixed hy hm hp hq ht hu hk hk' hw hb hl hw' he t ht'

theorem cap (hj : Keller P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hp : Bound (dir (-1) k) P p) (hq : Bound (dir (-1) k) Q q)
    (ht : (slice (reindex (dir (-1) k) p 1 P) m).eval 0 = 1)
    (hu : slice P m ≠ 0) (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 1) P b) (hb : k*m+m = b)
    (hl : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m)
    (hw' : (slice P m).rootMultiplicity 0 = w) (he : p+e = q)
    (t : Minors.Table (reindex (dir (-1) k) p 1 P) (reindex (dir (-1) k) q 1 Q)
      B m N d L) (ht' : border B = border (reindex (dir (-1) k) p 1 P)) :
    Cap m w k e N d L :=
  cap_powered (linear hj) hy hm hp hq ht hu hk hk' hw hb hl hw' he t ht'

end J2.RationalMinors

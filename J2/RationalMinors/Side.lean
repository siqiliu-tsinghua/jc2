module

public import J2.RationalMinors.Cap
import J2.Residue.Prepare

/-! # The minor bound on a side before the original crossing -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] {P Q B D : Plane K} {M L : ℕ → K[X]} {f g : K[X]}
    {m N d h i j : ℕ} {z : K}

variable {k p q e w n b : ℕ}

/-- Prepare one denominator for all the polynomial weights, even if the
degree in Y goes up away from the special fibre. -/
theorem prepare_table (hp : (border P).Monic) (hd : (border P).natDegree = m)
    (hm : 0 < m) (hn : 0 < N) (Q : Plane K) (d : ℕ) :
    ∃ B L, Minors.Table P Q B m N d L ∧ border B = border P := by
  obtain ⟨B,V,Z,hb,he,hv,hz⟩ := prepare hp hd hm hn
  choose R H T hr ht using fun j : ℕ => prepare_num hb hv hm (y K^j*Q) N
  refine ⟨B,fun j => slice (R j) (m-1),?_,he⟩
  intro j _
  exact ⟨R j,⟨hb,hr j,V,H j,Z,T j,⟨0,1,by simp [hv]⟩,hz,ht j⟩,rfl⟩

variable [CharZero K] [IsAlgClosed K]

/-- A side may have a different slope from the ratio of the two horizontal
degrees. Only the estimate at infinity uses that ratio. -/
theorem side_cap {u : ℕ} (hj : Keller P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hp : Bound (dir (-1) u) P p) (hq : Bound (dir (-1) u) Q q)
    (ht : (slice (reindex (dir (-1) u) p 1 P) m).eval 0 = 1)
    (hu : slice P m ≠ 0) (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 1) P b) (hb : k*m+m = b)
    (hl : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m)
    (hw' : (slice P m).rootMultiplicity 0 = w) (he : p+e = q)
    (t : Minors.Table (reindex (dir (-1) u) p 1 P) (reindex (dir (-1) u) q 1 Q)
      B m N d L) (ht' : border B = border (reindex (dir (-1) u) p 1 P)) :
    Cap m w u e N d L := by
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
  have hlim := hh.budget hj hy hm hd hs hn' hk hk' hw hb' hl (n := n) (by
    zify at ha ⊢
    linarith only [ho,ha])
  rw [hw'] at hlim
  exact hn.not_ge hlim

end J2.RationalMinors

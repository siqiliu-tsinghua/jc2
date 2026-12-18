module

public import J2.Small360.Light
public import J2.Small360.Peaks

/-! # Degree balance between the two horizontal sites -/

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

abbrev left (P : Plane K) := reindex (dir (-1) 5) 10 1 P
abbrev right (Q : Plane K) := reindex (dir (-1) 5) 15 1 Q

structure Axes (P Q : Plane K) (t : K) : Prop where
  source : Keller P Q
  height : Bound (axis 1) P (↑(40:ℕ))
  total : Bound (dir 1 1) P (↑(240:ℕ))
  first : Bound (dir (-1) 5) P 10
  second : Bound (dir (-1) 5) Q 15
  unit : (slice (left P) 40).eval 0 = 1
  nonzero : slice P 40 ≠ 0
  degree : (slice P 40).natDegree = 5*40
  origin : (slice P 40).rootMultiplicity 0 = 190
  other : ∀ u : K, u ≠ 0 → u ≠ t → (slice P 40).rootMultiplicity u = 0

variable {L' : ℕ → K[X]}

theorem Axes.balance (h : Axes P Q t)
    (hr : Rows P Q 40 9 A M) (hd : A*slice P 40 ≠ 0)
    (ht : Minors.Table (left P) (right Q) B 40 128 9 L') (hb : border B = border (left P))
    (hs : Sharp (principal L' k).det i)
    (hi : i < 128) (hk : k ≤ 10) (he : k*5+k*k*5 = n+i)
    (he' : 4*l+4 = k*k) (hh : l+n < 5*k*k) :
    Exact (A*slice P 40) M k t := by
  obtain ⟨hn,ho⟩ := hr.origin h.height (by decide) h.first h.second h.unit hd (h := k)
    (n := 128) (l := i) hk (by
      intro B' L'' u hu'
      have eq (j : ℕ) (hj : j < 128) := principal_congr ht u (hb.trans hu'.symm) hk hj
      exact ⟨X_pow_dvd_iff.mpr fun j hj =>
        (eq j (hj.trans hi)).symm.trans (X_pow_dvd_iff.mp hs.1 j hj), (eq i hi).symm.trans_ne hs.2⟩)
  have hz : k*(A*slice P 40).rootMultiplicity 0 ≤ (principal M k).det.rootMultiplicity 0+n := by
    zify at he ⊢
    linear_combination ho + he
  have hi' := hr.infinity h.source h.height (by decide) hd hk hn h.degree (by decide)
    h.total (by decide)
  refine ⟨hn,?_⟩
  by_contra! hv
  have hn' := mul_ne_zero hn (pow_ne_zero l (X_sub_C_ne_zero t))
  have hx := single hd hn' (h := k) (n := n) (by
    rw [rootMultiplicity_mul hn']
    omega) (by
      intro u hu
      rw [rootMultiplicity_mul hn']
      by_cases ht : u = t
      · subst u
        rw [order_pow (X_sub_C_ne_zero t),simple_order (f := X-C t) (by simp) (by simp),mul_one]
        rw [mul_assoc 4 k] at hv
        omega
      have hh' := h.other u hu ht
      have hx := hr.finite h.source h.height hd hk hn (z := u) (by omega)
      rw [hh'] at hx
      omega)
  rw [natDegree_mul hn (pow_ne_zero _ (X_sub_C_ne_zero _)),natDegree_pow,
    natDegree_X_sub_C,mul_one] at hx
  omega

theorem Axes.reach (h : Axes P Q t) (ht : (slice P 40).rootMultiplicity t = 10)
    (hf : Face 2 3 5 4 20 (left P) (right Q) f J)
    (hz : f.rootMultiplicity 0 = 1) (hu : ∀ t, f.rootMultiplicity t ≤ 3)
    (ha : ∃ t, 2 ≤ f.rootMultiplicity t) :
    ∃ A M, Rows P Q 40 9 A M ∧ A*slice P 40 ≠ 0 ∧
      Exact (A*slice P 40) M 4 t ∧ Exact (A*slice P 40) M 10 t := by
  obtain ⟨A,M,hA,hr⟩ := rows (Q := Q) h.height (by decide) h.nonzero 9
  have hd := mul_ne_zero hA h.nonzero
  obtain ⟨B,L,hL,hb⟩ := local_table (reindex_y _ h.height) (by decide) h.unit
    (right Q) (by decide : 0 < 128) 9
  have hc : Cap 40 190 5 5 128 9 L := cap h.source h.height (by decide) h.first h.second h.unit h.nonzero
    h.degree (by decide) h.total (by decide) (by
      intro u hu
      by_cases he : u = t
      · rw [he,ht];decide
      rw [h.other _ hu he];decide) h.origin (e := 5) rfl hL hb
  obtain ⟨h₄,h₁₀⟩ := peaks hf hu hL hb hc hz ha
  exact ⟨_,_,hr,hd,
    h.balance hr hd hL hb h₄ (by decide) (by decide) (n := 76) rfl (l := 3) rfl (by decide),
    h.balance hr hd hL hb h₁₀ (by decide) (by decide) (n := 475) rfl (l := 24) rfl (by decide)⟩

end J2.Small360

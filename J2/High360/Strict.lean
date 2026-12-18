module

public import J2.High360.Rounding
public import J2.RationalMinors.Shift

/-! # Sharper budgets for the first and second principal determinants -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

open RationalMinors Minors
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}

abbrev top (P : Plane K) := reindex (dir (-1) 4) 24 1 P
abbrev next (Q : Plane K) := reindex (dir (-1) 4) 36 1 Q

def Limit (M : ℕ → K[X]) : Prop :=
  (X^13 ∣ M 0 → (M 0).coeff 13 = 0) ∧
    (X^26 ∣ (principal M 2).det → (principal M 2).det.coeff 26 = 0)

omit [CharZero K] [IsAlgClosed K] in
theorem Limit.move {L : ℕ → K[X]} (ht : Limit M)
    (t : Minors.Table P Q B 48 180 1 M)
    (u : Minors.Table (center z P) (center z Q) (center z B) 48 180 1 L) : Limit L := by
  constructor
  · intro hd
    have he (i : ℕ) (hi : i ≤ 13) : (M 0).coeff i = 0 ↔ (L 0).coeff i = 0 := by
      rw [← one M,← one L]
      exact centered_zero t u (by decide) (h := 0) (by decide)
        (i := i) (by omega)
    exact (he _ le_rfl).mp (ht.1 (X_pow_dvd_iff.mpr (fun j hj =>
      (he _ hj.le).mpr (X_pow_dvd_iff.mp hd _ hj))))
  intro hd
  have he (i : ℕ) (hi : i ≤ 26) := centered_zero t u (by decide) (h := 1) (by decide)
    (i := i) (by omega)
  exact (he _ le_rfl).mp (ht.2 (X_pow_dvd_iff.mpr (fun j hj =>
    (he _ hj.le).mpr (X_pow_dvd_iff.mp hd _ hj))))

theorem strict (hk : Keller P Q) (hy : Bound (axis 1) P 48)
    (hp : Bound (dir (-1) 4) P 24) (hq : Bound (dir (-1) 4) Q 36)
    (hw : Bound (dir 1 1) P 240) (hu : (slice (top P) 48).eval 0 = 1)
    (hn : slice P 48 ≠ 0) (hd : (slice P 48).natDegree = 192)
    (ho : (slice P 48).rootMultiplicity 0 = 168) (h₁ : ∃ a : K, (slice P 48).rootMultiplicity a = 8)
    (t : Minors.Table (top P) (next Q) B 48 180 1 M) (hb : border B = border (top P)) :
    Limit M := by
  have hl (v : K) (hv : v ≠ 0) : (slice P 48).rootMultiplicity v < 48 := by
    have := Cover.two_orders hn hv
    rw [hd,ho] at this
    omega
  constructor
  · intro h
    have hc : Cap 48 168 4 12 180 1 M := cap hk hy (by decide) hp hq hu hn (k := 4) hd (by decide) hw
      (by decide) hl ho (e := 12) rfl t hb
    simpa only [one] using hc (h := 1) (i := 13) (n := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by rw [one]; exact h)
  intro hx
  by_contra hne
  obtain ⟨A,L,ha,hL⟩ := rows (Q := Q) hy (by decide) hn 1
  have hu' := mul_ne_zero ha hn
  obtain ⟨hn',ho'⟩ := hL.origin hy (by decide) hp hq hu hu' (h := 2) (n := 180) (l := 26)
    (by decide) (by
      intro B' L' u he
      have eq (j : ℕ) (hj : j < 180) := principal_congr t u (hb.trans he.symm)
        (h := 2) (by decide) hj
      exact ⟨X_pow_dvd_iff.mpr fun j hj =>
        (eq j (by omega)).symm.trans (X_pow_dvd_iff.mp hx j hj), (eq 26 (by decide)).symm.trans_ne hne⟩)
  have hi := hL.infinity hk hy (by decide) hu' (by decide) hn' (k := 4) hd
    (by decide) hw (by decide)
  have hs : 2*(A*slice P 48).rootMultiplicity 0 ≤ (principal L 2).det.rootMultiplicity 0+14 := by
    change (2:ℤ)*((A*slice P 48).rootMultiplicity 0:ℤ)+26 =
      ((principal L 2).det.rootMultiplicity 0:ℤ)+2*(36-24)+2*2*4 at ho'
    omega
  exact strict_order hu' hn' hn hi hd hs ho h₁
    (fun z hz => hL.finite hk hy hu' (by decide) hn' (hl z hz))

end J2.High360

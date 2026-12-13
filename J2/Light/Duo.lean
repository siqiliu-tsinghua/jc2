module

public import J2.Light.Pair
public import J2.Cover.Orbit

/-! # Interpolation at two disjoint regular centers -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q S T : Plane K} {a n m q : ℕ}

structure Duo (K : Type*) [Field K] where
  v : Probe K
  w : Probe K
  ne : v.z ≠ w.z

namespace Duo
variable {d : Duo K}

def Both (d : Duo K) (a n : ℕ) (P : Plane K) :=
  Deep a n (d.v.app P) ∧ Deep a n (d.w.app P)

theorem Both.sub (h : d.Both a n P) (g : d.Both a n Q) : d.Both a n (P-Q) := by
  unfold Both
  rw [map_sub,map_sub]
  exact ⟨h.1.sub g.1,h.2.sub g.2⟩

theorem Both.pow (h : d.Both a n P) (j : ℕ) : d.Both a (j*n) (P^j) := by
  unfold Both
  rw [map_pow,map_pow]
  exact ⟨h.1.pow j,h.2.pow j⟩

theorem Both.dvd (h : d.Both a n P) (hd : P ∣ Q) : d.Both a n Q :=
  ⟨h.1.dvd (map_dvd _ hd),h.2.dvd (map_dvd _ hd)⟩

theorem Both.pad (h : d.Both a n P) (q : ℕ) : d.Both a (q+n) (x K^q*P) := by
  have hh (v : Probe K) : Deep a q (v.app (x K^q)) := by
    rw [map_pow,Probe.app,subst_x]
    have ht := ((x_deep (K := K) a).dvd (dvd_mul_right _ v.I)).pow q
    rwa [mul_one] at ht
  unfold Both
  rw [map_mul,map_mul]
  exact ⟨(hh _).mul h.1,(hh _).mul h.2⟩

theorem low_order (hp : Low P n) (he : P = x K^q*T) (ht : border T ≠ 0) :
    (border T).natDegree < n := by
  rw [he] at hp
  exact (Polynomial.natDegree_lt_iff_degree_lt ht).mpr (low_border (low_of_pad hp))

/-- Each center contributes at least m+1 zeros to every row before q. -/
theorem Both.divide (h : d.Both a n P) (hl : Low P (2*(m+1)))
    (hn : q+a*m ≤ n) : x K^q ∣ P := by
  by_cases hz : P = 0
  · rw [hz]; exact dvd_zero _
  obtain ⟨i,T,he,ht⟩ := first_nonzero_row hz
  have hh := low_order hl he ht
  have hs := Cover.two_orders ht d.ne
  have hi : q ≤ i := by
    by_contra! hv
    have hu (v : Probe K) (hd : Deep a n (v.app P)) :
        m < (border T).rootMultiplicity v.z := by
      by_contra! hle
      have := Nat.mul_le_mul_left a hle
      have := v.order hd he ht
      omega
    have := hu d.v h.1
    have := hu d.w h.2
    omega
  rw [he]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _

variable [CharZero K] [IsAlgClosed K]

theorem lift_one {v : Probe K} (hs : Starts (v.app P) n)
    (ha : 0 < a) (hn : 1 < n) (hp : Deep a (a*n) (v.app P))
    (hd : x K^a ∣ P-S^n) : Deep a a (v.app S) := by
  obtain ⟨T,ht⟩ := hd
  have h : v.app P-(v.app S)^n = x K^a*(v.I^a*v.app T) := by
    rw [← map_pow,← map_sub,ht,v.pad]
  have hu : Starts (v.app P) (n*1) := by simpa
  have hh := (starts_pow hu h ha (by omega)).power_bound (a := a) (b := 1)
    hu (by decide) hn (by simpa [Deep] using hp) ⟨_,h⟩ (by simp) ha
  simpa [Deep] using hh

/-- The first discrepancy from a power has too many zeros to fit the row. -/
theorem Both.lift (h : d.Both a (a*n) P) (ha : 0 < a) (hn : 1 < n)
    (hv : Starts (d.v.app P) n) (hw : Starts (d.w.app P) n)
    (he : border P = (border S)^n) (hl : Low (P-S^n) (2*(n-1))) :
    d.Both a a S := by
  suffices hd : x K^a ∣ P-S^n from ⟨lift_one hv ha hn h.1 hd,lift_one hw ha hn h.2 hd⟩
  by_cases hz : P-S^n = 0
  · rw [hz]; exact dvd_zero _
  obtain ⟨i,T,hi,ht⟩ := first_nonzero_row hz
  have h₁ : 0 < i := by
    by_contra! hi'
    rw [show i = 0 by omega,pow_zero,one_mul] at hi
    exact ht (by rw [← hi,map_sub,map_pow,he,sub_self])
  have ha' : a ≤ i := by
    by_contra! hh
    have hr : PowerRow n P i (border T) := ⟨h₁,ht,S,T,hi,rfl⟩
    have := d.v.power_order h.1 hv hn hr hh.le
    have := d.w.power_order h.2 hw hn hr hh.le
    have := low_order hl hi ht
    have := Cover.two_orders ht d.ne
    omega
  rw [hi]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ ha') _

end Duo
end J2.Light

module

public import J2.Poles.Face
public import J2.Residue.RootSum
public import J2.OneFifty.Endgame

/-! # First residues supported on at most two roots -/

@[expose] public section
noncomputable section
namespace J2.Poles.Face
open Polynomial Residue

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B R : Plane K} {f : K[X]} {J v z : K} {r s D c m l k n N i : ℕ}

/-- All roots of order at most `l` are silent through index `n`. -/
theorem light_through (h : Face r s D c m P Q f J) (hk : 0 < k) (hl : k ≤ l)
    (hc : c*l ≤ D) (hd : (↑(r*D:ℕ)+n-↑(s*D:ℕ):ℤ)*↑(r*l:ℕ) < ↑(r*D:ℕ))
    (hN : n+2*(r*D) < N) (hi : i ≤ n)
    (hv : Value (center z P) (center z Q) (r*k) N i v) : v = 0 := by
  obtain ⟨T,U,hw,hb,he⟩ := hv
  by_contra hn
  have hr : 0 < r := lt_trans Nat.zero_lt_one h.left
  have ht : c*(r*k) ≤ r*D := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left c hl).trans hc)
  have hh := hw.weight (Nat.mul_pos hr hk) hb (by omega : i+2*(r*D) < N)
    (he.trans_ne hn) (h.source.centered z) (by exact_mod_cast ht)
  have hu := hh.trans (mul_le_mul_of_nonneg_right
    (by omega : (↑(r*D:ℕ)+i-↑(s*D:ℕ):ℤ) ≤ ↑(r*D:ℕ)+n-↑(s*D:ℕ))
    (Int.natCast_nonneg _))
  by_cases ha : (0:ℤ) ≤ ↑(r*D:ℕ)+n-↑(s*D:ℕ)
  · exact hd.not_ge (hu.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.mul_le_mul_left r hl) ha))
  have := hu.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (Int.natCast_nonneg _))
  have := Nat.mul_pos hr h.dp
  omega

/-- If the selected heavy roots cannot occur three times, the leading term is
controlled by a single nonzero test and the exclusion of an opposite pair. -/
theorem two_contributors (h : Face r s D c m P Q f J) (hw : Piece P Q B R (r*m) N)
    (hz : f.rootMultiplicity z = k) (hk : 0 < k) (hm : m < 3*k)
    (ho : ∀ x, f.rootMultiplicity x ≤ l ∨ f.rootMultiplicity x = k)
    (hc : c*l ≤ D) (hd : (↑(r*D:ℕ)+n-↑(s*D:ℕ):ℤ)*↑(r*l:ℕ) < ↑(r*D:ℕ))
    (hN : n+2*(r*D) < N)
    (he : ∀ x, f.rootMultiplicity x = k → ∀ i < n, ∀ u,
      Value (center x P) (center x Q) (r*k) N i u → u = 0)
    (hn : ∀ u, Value (center z P) (center z Q) (r*k) N n u → u ≠ 0)
    (hp : ∀ x, x ≠ z → f.rootMultiplicity x = k → ∀ u,
      Value (center z P) (center z Q) (r*k) N n u →
      Value (center x P) (center x Q) (r*k) N n (-u) → False) :
    X^n ∣ slice R (r*m-1) ∧ (slice R (r*m-1)).coeff n ≠ 0 := by
  have hr : 0 < r := lt_trans Nat.zero_lt_one h.left
  have hb : 0 < m := by
    have := order_le_degree f z
    rw [h.degree,hz] at this
    omega
  have sum (i : ℕ) (hi : i ≤ n) :
      ∃ w : K → K, (∑ x ∈ f.roots.toFinset, w x) = (slice R (r*m-1)).coeff i ∧
        (∀ x ∈ f.roots.toFinset, f.rootMultiplicity x ≤ l → w x = 0) ∧
        ∀ x, f.rootMultiplicity x = k → Value (center x P) (center x Q) (r*k) N i (w x) := by
    have hh : AtIndex P Q (r*m) N i (entry R i (r*m-1)) := ⟨B,R,hw,rfl⟩
    obtain ⟨w,hs,hv⟩ := hh.root_sum (f := f) (c := 1) (by rw [map_one,one_mul,h.first])
      one_ne_zero h.monic h.degree hr hb (by omega)
    refine ⟨w,by rw [slice_coeff,hs],?_,?_⟩
    · intro x hx hl
      exact h.light_through ((GD.root_mem h.monic.ne_zero).mp hx) hl hc hd hN hi
        (hv x ((mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp hx)))
    intro x hx
    have ht := hv x ((rootMultiplicity_pos h.monic.ne_zero).mp (hx.symm ▸ hk))
    rwa [hx] at ht
  constructor
  · refine X_pow_dvd_iff.mpr fun i hi => ?_
    obtain ⟨w,hs,hl,hv⟩ := sum i hi.le
    rw [← hs]
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases ho x with ha|ha
    · exact hl x hx ha
    exact he x ha i hi _ (hv _ ha)
  intro hzero
  obtain ⟨w,hs,hl,hv⟩ := sum n le_rfl
  rw [hzero] at hs
  have hz' : z ∈ f.roots.toFinset := (GD.root_mem h.monic.ne_zero).mpr (hz.symm ▸ hk)
  by_cases ha : ∀ x, x ≠ z → f.rootMultiplicity x ≤ l
  · rw [Finset.sum_eq_single_of_mem z hz' (fun x hx hu => hl _ hx (ha x hu))] at hs
    exact hn _ (hv _ hz) hs
  push Not at ha
  obtain ⟨x,hx,hl'⟩ := ha
  have ha := (ho x).resolve_left hl'.not_ge
  have hx' : x ∈ f.roots.toFinset := (GD.root_mem h.monic.ne_zero).mpr (ha.symm ▸ hk)
  have ht : ∑ y ∈ ({x,z} : Finset K), w y = 0 := by
    rw [← hs]
    refine Finset.sum_subset ?_ ?_
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl <;> assumption
    intro y hy he
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
    have hb' := three_orders h.monic.ne_zero he.1 he.2 hx
    rw [hz,ha,h.degree] at hb'
    exact hl _ hy ((ho y).resolve_right (by omega))
  rw [Finset.sum_pair hx] at ht
  exact hp x hx ha _ (hv z hz) (by rw [← eq_neg_of_add_eq_zero_left ht]; exact hv x ha)

end J2.Poles.Face

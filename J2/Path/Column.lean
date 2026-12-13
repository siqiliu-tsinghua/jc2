module

public import J2.Residue.Gap
public import J2.Path.Sieve
public import J2.Crossing.Direct

/-! # Residue data on consecutive integral columns -/

@[expose] public section
noncomputable section
namespace J2
open Residue MvPolynomial

variable {K : Type*} [Field K] {P Q H : Plane K} {z p : K}
  {r s g M B A q u v l D c E F k n a γ : ℕ}

def columnAt (u E : ℕ) (P : Plane K) := reindex (mixed u 1) E 1 P

theorem Bound.column_at (hp : Bound (mixed u 1) P E) (hd : P.totalDegree = r*g)
    (he : E+r*g = n*γ) (hg : γ = u+1) :
    Level (dir 1 γ) (columnAt u E P) n := by
  have h := hp.column
  rw [hd,← Nat.cast_add,he,Nat.cast_mul] at h
  unfold Level
  rw [dir_one]
  simp only [hg,Nat.cast_add,Nat.cast_one] at h ⊢
  exact h

theorem Bound.column_base (hp : Bound (mixed u 1) P E) (hn : col H ≠ 0)
    (hd : (col H).natDegree = B) (hz : (col H).rootMultiplicity z = k)
    (ha : p ≠ 0) (he : face (mixed u 1) E P = C p*H^r) :
    border (columnAt u E P) ≠ 0 ∧ (border (columnAt u E P)).natDegree = r*B ∧
    (border (columnAt u E P)).rootMultiplicity z = r*k := by
  have hh : border (columnAt u E P) = Polynomial.C p*(col H)^r := by
    rw [columnAt,hp.border_reindex,he]
    change col _ = _
    rw [map_mul,map_pow,col_C]
  have h₁ := mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero r hn)
  simp only [hh,Polynomial.natDegree_C_mul ha,Polynomial.natDegree_pow,hd,
    Polynomial.rootMultiplicity_mul h₁,Polynomial.rootMultiplicity_C,zero_add,order_pow hn,hz]
  exact ⟨h₁,trivial,trivial⟩

theorem Bound.column_between (hu : Bound (mixed u 1) P E) (hv : Bound (mixed v 1) P F)
    (ha : u = v+a) (he : (E:ℤ) = F+(a:ℤ)*k) :
    Bound (inward a 1) (columnAt u E P) (-((a:ℤ)*k)) ∧
    reindex (inward a 1) (-((a:ℤ)*k)) 1 (columnAt u E P) = columnAt v F P := by
  have hw (m : Exponent) (hm : m ∈ P.support) :
      -((a:ℤ)*k)-wt (inward a 1) (idx (E-wt (mixed u 1) m).toNat (m 1)) =
        F-wt (mixed v 1) m := by
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hu m hm)),
      wt_mixed,wt_mixed,he,ha,Nat.cast_add]
    ring
  constructor
  · intro d hd
    obtain ⟨m,hm,rfl⟩ := reindex_hit hd
    exact sub_nonneg.mp ((hw m hm).symm ▸ sub_nonneg.mpr (hv m hm))
  · rw [columnAt,columnAt,P.as_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [reindex_monomial,reindex_monomial,reindex_monomial,idx_right,hw m hm]

theorem columnAt_source [CharZero K] (hp : Bound (mixed u 1) P E)
    (hq : Bound (mixed u 1) Q F) (hj : Keller P Q) (hc : c = u-1) (hu : 1 ≤ u) :
    Source (columnAt u E P) (columnAt u F Q) E F c := by
  obtain ⟨J,_,he⟩ := hj
  exact ⟨_,by rw [columnAt,columnAt,column_source hp hq he,hc,Nat.cast_sub hu,Nat.cast_one]⟩

end J2

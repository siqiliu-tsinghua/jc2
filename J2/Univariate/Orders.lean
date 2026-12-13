module

public import J2.Univariate.Change
public import J2.Univariate.Relation
public import J2.Local.Pure

/-! # Reading degree and root orders from a homogeneous row relation -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {f g h : Polynomial K} {A B t : ℤ} {m n : ℕ}

theorem RowRel.sub (e : RowRel A B f g) (d : RowRel A B f h) : RowRel A B f (g-h) := by
  unfold RowRel at *
  rw [map_sub]
  linear_combination e - d

variable [CharZero K]

theorem RowRel.cancel (ht : t ≠ 0) (e : RowRel (t*A) (t*B) f g) :
    RowRel A B f g := by
  unfold RowRel at *
  simp only [Int.cast_mul,mul_assoc] at *
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr ht) e

theorem RowRel.unique (e : RowRel A B f g) (d : RowRel A B f h) (ha : A ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ g = C c * h := by
  apply proportional_polynomials hh hg
  apply mul_left_cancel₀ (mul_ne_zero (Int.cast_ne_zero.mpr ha : (A:Polynomial K) ≠ 0) hf)
  unfold RowRel at *
  linear_combination h*e - g*d

theorem RowRel.degrees (e : RowRel A B f g) (ha : 0 < A) (hf : f ≠ 0)
    (hg : g ≠ 0) (hd : 0 < f.natDegree) :
    A*(g.natDegree:ℤ) = B*f.natDegree := by
  obtain ⟨c,hc,he⟩ := e.proportional ha hf hg hd
  have hb := e.nonneg ha hf hg hd
  have hh := congrArg natDegree he
  rw [natDegree_pow,natDegree_C_mul hc,natDegree_pow] at hh
  have hh' := congrArg (Nat.cast : ℕ → ℤ) hh
  rwa [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb] at hh'

theorem RowRel.orders (e : RowRel A B f g) (ha : 0 < A) (hf : f ≠ 0)
    (hg : g ≠ 0) (hd : 0 < f.natDegree) (z : K) :
    A*(g.rootMultiplicity z:ℤ) = B*f.rootMultiplicity z := by
  obtain ⟨c,hc,he⟩ := e.proportional ha hf hg hd
  have hb := e.nonneg ha hf hg hd
  have hh := congrArg (rootMultiplicity z) he
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hf)),
    rootMultiplicity_C,zero_add,order_pow hf,order_pow hg] at hh
  have hh' := congrArg (Nat.cast : ℕ → ℤ) hh
  rwa [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb] at hh'

theorem RowRel.pure [IsAlgClosed K] (e : RowRel (m:ℤ) (n:ℤ) f g) (hm : 0 < m)
    (hf : f ≠ 0) (hg : g ≠ 0) (hd : f.natDegree = m) (hc : Nat.Coprime m n) :
    ∃ z c : K, c ≠ 0 ∧ f = C c*(X-C z)^m := by
  have hp : 0 < f.natDegree := hd.symm ▸ hm
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f (by simp [degree_eq_natDegree hf,hp.ne'])
  have hr := (rootMultiplicity_pos hf).mpr hz
  have he := e.orders (by omega) hf hg hp z
  have hdv : m ∣ f.rootMultiplicity z := hc.dvd_of_dvd_mul_left
    ⟨g.rootMultiplicity z,by exact_mod_cast he.symm⟩
  exact ⟨z,full_multiplicity hf hd (le_antisymm ((order_le_degree f z).trans_eq hd)
    (Nat.le_of_dvd hr hdv))⟩

end J2

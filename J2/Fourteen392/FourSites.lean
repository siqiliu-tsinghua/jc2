module

public import J2.Fourteen392.Double

/-! # 两个四重根以外恰有四个单根 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction
variable {u : Finset K}

def pair (a : K) := X*(X-C a)

structure FourSites (f : K[X]) (a : K) (u : Finset K) : Prop where
  apart : a ≠ 0
  atZero : f.rootMultiplicity 0 = 4
  atOther : f.rootMultiplicity a = 4
  count : u.card = 4
  nz : 0 ∉ u
  na : a ∉ u
  roots : f.roots.toFinset = insert 0 (insert a u)
  order : ∀ z ∈ u, f.rootMultiplicity z = 1
  factor : f = pair a^4 * sites u id

omit [CharZero K] in
theorem Twelve.sites_four (h : Twelve P Q f J) (h₀ : f.rootMultiplicity 0 = 4)
    (ha : a ≠ 0) (h₁ : f.rootMultiplicity a = 4) : ∃ u, FourSites f a u := by
  let s := f.roots.toFinset.erase 0
  let u := s.erase a
  have ha' : a ∈ s := Finset.mem_erase.mpr ⟨ha,
    (GD.root_mem h.monic.ne_zero).mpr (by omega)⟩
  have hn : 0 ∉ u := fun ht => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase ht)
  have he : a ∉ u := Finset.notMem_erase _ _
  have hr : f.roots.toFinset = insert 0 (insert a u) := by
    rw [show insert a u = s from Finset.insert_erase ha']
    exact (Finset.insert_erase ((GD.root_mem h.monic.ne_zero).mpr (show 0 < f.rootMultiplicity 0 by omega))).symm
  have hh : (∑ z ∈ u, f.rootMultiplicity z) = 4 := by
    have ht : (∑ z ∈ f.roots.toFinset, f.rootMultiplicity z) = 12 := by rw [GD.degree_sum,h.degree]
    rw [hr,Finset.sum_insert (by simp [Ne.symm ha,hn]),Finset.sum_insert he,h₀,h₁] at ht
    omega
  obtain ⟨w,hw⟩ := h.single
  have hw' : w ∈ u := by
    have hw₀ : w ≠ 0 := by rintro rfl; omega
    have hw₁ : w ≠ a := by rintro rfl; omega
    exact Finset.mem_erase.mpr ⟨hw₁,Finset.mem_erase.mpr ⟨hw₀,
      (GD.root_mem h.monic.ne_zero).mpr (by omega)⟩⟩
  have hs (z : K) (hz : z ∈ u) : f.rootMultiplicity z = 1 := by
    have hzi := (GD.root_mem h.monic.ne_zero).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    rcases h.orders z with ht|ht
    · omega
    have hwn : w ≠ z := by rintro rfl; omega
    have hx := Finset.single_le_sum (s := u.erase z) (f := fun y => f.rootMultiplicity y)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hwn,hw'⟩)
    rw [← Finset.add_sum_erase _ _ hz] at hh
    omega
  have hc : u.card = 4 := by
    rw [Finset.sum_congr rfl hs] at hh
    simpa using hh
  refine ⟨u,ha,h₀,h₁,hc,hn,he,hr,hs,?_⟩
  have hf := (IsAlgClosed.splits f).eq_prod_roots_of_monic h.monic
  rw [Finset.prod_multiset_map_count,hr,Finset.prod_insert (by simp [Ne.symm ha,hn]),
    Finset.prod_insert he] at hf
  simp only [count_roots,h₀,h₁,map_zero,sub_zero] at hf
  rw [pair,mul_pow,mul_assoc]
  refine hf.trans (congrArg (X^4*·) (congrArg ((X-C a)^4*·) (Finset.prod_congr rfl fun z hz => ?_)))
  rw [hs z hz,pow_one]; rfl

end J2.Fourteen392

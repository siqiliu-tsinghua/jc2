module

public import J2.GD.Division

/-! # Arithmetic form of (247), counting each distinct root once -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.GD

variable {K : Type*} [Field K] {f J B N D : Polynomial K} {m n : ℕ} {c z : K}

theorem root_mem (hf : f ≠ 0) : z ∈ f.roots.toFinset ↔ 0 < f.rootMultiplicity z := by
  rw [Multiset.mem_toFinset,mem_roots hf,rootMultiplicity_pos hf]

def fractional (m n a : ℕ) : ℕ := if n ∣ m*a then 0 else 1

theorem fractional_zero (m n : ℕ) : fractional m n 0 = 0 := by simp [fractional]

theorem Parts.fractional_count (h : Parts n (f^m) J B) (hf : f ≠ 0) :
    (∑ z ∈ f.roots.toFinset, fractional m n (f.rootMultiplicity z)) =
      B.roots.toFinset.card := by
  have ho (a : K) : a ∈ B.roots.toFinset ↔ ¬n ∣ m*f.rootMultiplicity a := by
    rw [root_mem h.frac_ne,h.residue hf,Nat.dvd_iff_mod_eq_zero]
    omega
  have hs : B.roots.toFinset ⊆ f.roots.toFinset := by
    intro a ha
    rw [root_mem hf]
    exact Nat.pos_of_ne_zero fun hz => (ho a).mp ha (by rw [hz,mul_zero]; exact dvd_zero _)
  rw [← Finset.sum_subset hs (f := fun z => fractional m n (f.rootMultiplicity z))
    (by intro z _ hn; exact ite_eq_left (not_not.mp (mt (ho z).mpr hn)))]
  calc
    _ = ∑ _z ∈ B.roots.toFinset, 1 := Finset.sum_congr rfl (fun a ha => ite_eq_right ((ho a).mp ha))
    _ = _ := by simp

variable [IsAlgClosed K]

theorem degree_sum (f : Polynomial K) :
    (∑ z ∈ f.roots.toFinset, f.rootMultiplicity z) = f.natDegree := by
  simp only [← count_roots,Multiset.toFinset_sum_count_eq,
    (IsAlgClosed.splits f).natDegree_eq_card_roots]

theorem Parts.floor_sum (h : Parts n (f^m) J B) (hf : f ≠ 0) :
    (∑ z ∈ f.roots.toFinset, m*f.rootMultiplicity z/n) = J.natDegree := by
  have hs : J.roots.toFinset ⊆ f.roots.toFinset := by
    intro z hz
    rw [root_mem hf]
    rw [root_mem h.int_ne,h.floor hf] at hz
    exact Nat.pos_of_ne_zero fun he => by rw [he,mul_zero,Nat.zero_div] at hz; omega
  simp only [← h.floor hf]
  rw [← Finset.sum_subset hs (f := fun z => J.rootMultiplicity z) (by
    intro z _ hn; rw [root_mem h.int_ne] at hn; omega)]
  exact degree_sum J

theorem Negative.count [CharZero K] (e : Negative m n f N D c) :
    (∑ z ∈ f.roots.toFinset, fractional m n (f.rootMultiplicity z)) ≤
      (∑ z ∈ f.roots.toFinset, m*f.rootMultiplicity z/n)+1 := by
  obtain ⟨J,B,h⟩ := parts (pow_ne_zero m e.nz) e.den
  rw [h.fractional_count e.nz,h.floor_sum e.nz]
  exact h.count e

end J2.GD

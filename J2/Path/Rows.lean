module

public import J2.Path.Horizontal

/-! # Checking every light point and the degree budget on the horizontal row -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2
open Opposite

namespace Sieve

def rowTest (A b : ℕ) (l : List ℕ) : Bool :=
  (decide (l.length ≤ 1) ||
    decide (b ∣ A ∧ GD.common b l*(A/b-1) ≤ GD.excess 1 b l)) &&
  l.all fun i => decide (b < i) || (decide (i < b) && lowerOK i b)

def rows (A b D c : ℕ) : List (List ℕ) :=
  (partitions D c (A/b) A A).filter (rowTest A b)

end Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H T : Plane K} {r s A b M B u v D c k : ℕ} {z t : K}
  {f S : Polynomial K}

omit [IsAlgClosed K] in
theorem Clock.card_le {m n : ℕ} {a : K} (h : Clock m n f S a) :
    (masses f).length ≤ S.natDegree := by
  have hh := natDegree_le_of_dvd (GD.rad_dvd h.nz fun _ hz => (h.at_root hz).1) h.nonzero
  rwa [masses,List.length_insertionSort,List.length_map,Finset.length_toList,← GD.rad_degree]

theorem horizontal_degree (h : Clock 1 b f S 1) (hd : f.natDegree = A) (hl : b < A) :
    (masses f).length ≤ A/b ∧
      ((masses f).length ≤ 1 ∨ b ∣ A ∧ GD.common b (masses f)*(A/b-1) ≤ GD.excess 1 b (masses f)) := by
  have hc := h.card_le
  have hp : 0 < f.natDegree := by omega
  rcases le_or_gt S.natDegree 1 with hs|hs
  · refine ⟨(Nat.le_div_iff_mul_le h.den).mpr ?_,Or.inl (hc.trans hs)⟩
    exact (Nat.mul_le_mul_right _ (hc.trans hs)).trans (by rw [one_mul]; exact hl.le)
  have he := h.degree hp hs
  rw [one_mul,hd] at he
  have hx := h.excess hp (GD.common_pos h.den (masses f)) (GD.common_dvd _ _) (by
    intro z
    simpa using (GD.order_dvd (n := b) (m := 1) h.nz z))
  rw [← masses_sum f (fun i => 1*i-b)] at hx
  rw [he,Nat.mul_div_cancel_left _ h.den]
  exact ⟨hc,Or.inr ⟨dvd_mul_right _ _,hx⟩⟩

namespace Horizontal

theorem rowTest (h : Horizontal P Q T r s A b) : Sieve.rowTest A b (masses (row T)) = true := by
  obtain ⟨_,hs⟩ := h.clock
  have hh := horizontal_degree hs h.degree h.gt
  simp only [Sieve.rowTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨hh.2,fun i hi => ?_⟩
  obtain ⟨t,_,rfl⟩ := (masses_mem _).mp hi
  have hn := hs.no_resonance t
  rw [one_mul] at hn
  rcases hn.lt_or_gt with ht|ht
  · exact .inr ⟨ht,h.at_light ht⟩
  exact .inl ht

theorem rows (h : Horizontal P Q T r s A b)
    (hb : Branch (translateX t P) (translateX t Q) H z (A+b) r s M B u v D c k) :
    masses (row T) ∈ Sieve.rows A b D c := by
  obtain ⟨_,hs⟩ := h.clock
  refine List.mem_filter.mpr ⟨mem_partitions (masses_sorted _) ((masses_total _).trans h.degree)
    (fun i hi => ⟨masses_pos h.ne hi,h.step hb i hi⟩) ?_
    (horizontal_degree hs h.degree h.gt).1,h.rowTest⟩
  intro i hi
  obtain ⟨x,_,rfl⟩ := (masses_mem _).mp hi
  exact (order_le_degree _ x).trans_eq h.degree

end Horizontal
end J2

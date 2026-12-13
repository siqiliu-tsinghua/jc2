module

public import J2.OneSixtyFive.Ten

/-! # The vanishing sum for the largest multiplicity on the degree ten column -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue GD

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K} {J : K}
  {k p i : ℕ} {xs : List K}

namespace OneSixtyFive.Ten

variable [CharZero K] [IsAlgClosed K] (h : Ten P Q R f J)
include h

theorem collect (h₀ : f.rootMultiplicity 0 = 1) (hn : Nodes 4 5 8 f xs)
    (hk : 1 < k) (ht : ∀ z, f.rootMultiplicity z ≤ k)
    (hi : i = 6 ∨ i = 7) (hc : ∀ z, 0 < f.rootMultiplicity z → f.rootMultiplicity z < k →
      Silent P Q 2 (f.rootMultiplicity z) 40 i z) :
    let ys := xs.filter (fun z => f.rootMultiplicity z == k)
    ∃ w : K → K, (ys.map w).sum = 0 ∧
      ∀ z ∈ ys, Value (center z P) (center z Q) (2*k) 40 i (w z) := by
  let ys := xs.filter (fun z => f.rootMultiplicity z == k)
  have hy (z : K) (hz : z ∈ ys) : f.rootMultiplicity z = k :=
    beq_iff_eq.mp (List.mem_filter.mp hz).2
  have hs : (0::ys).Nodup := List.nodup_cons.mpr
    ⟨fun hz => (List.nodup_cons.mp hn.distinct).1 (List.mem_filter.mp hz).1,
      (List.nodup_cons.mp hn.distinct).2.filter _⟩
  have hz := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by omega)
  obtain ⟨w,hw,he⟩ := (h.table.forward 40).gather h.first h.monic h.degree hz (by decide)
    (by omega : i < 40) hs (fun z hu => by rw [hy z hu]; omega) (by
      intro z hu hv
      apply hc z hu
      apply (ht z).lt_of_ne
      intro he
      have hne : z ≠ 0 := by rintro rfl; omega
      exact hv (List.mem_filter.mpr ⟨hn.cover z hne hu,beq_iff_eq.mpr he⟩))
  refine ⟨w,hw.trans ?_,fun z hu => by rw [← hy z hu]; exact he z hu⟩
  rcases hi with rfl|rfl
  · exact h.vanish (E := 110) (F := 165) (u := 60) (by decide) rfl rfl (by decide) rfl (by decide)
  · exact h.vanish (E := 110) (F := 165) (u := 59) (by decide) rfl rfl (by decide) rfl (by decide)

theorem top_three (h₀ : f.rootMultiplicity 0 = 1) (hn : Nodes 4 5 8 f xs) :
    Cancel f (xs.filter (fun z => f.rootMultiplicity z == 3)) 3 7 := by
  obtain ⟨w,hw,he⟩ := h.collect h₀ hn (by decide : 1 < 3) (h.order_le h₀) (.inl rfl) (by
    intro z hz hl
    rcases (show f.rootMultiplicity z = 1 ∨ f.rootMultiplicity z = 2 by omega) with hu|hu
    · rw [hu]; exact h.single _ (by decide)
    · rw [hu]; exact h.early hu)
  exact ⟨_,w,div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h.jn)) (by norm_num),hw,
    fun z hz => h.seventh (beq_iff_eq.mp (List.mem_filter.mp hz).2) (he z hz)⟩

theorem top_two (h₀ : f.rootMultiplicity 0 = 1) (hn : Nodes 4 5 8 f xs)
    (ht : ∀ z ∈ xs, f.rootMultiplicity z ≤ 2) :
    Cancel f (xs.filter (fun z => f.rootMultiplicity z == 2)) 2 3 := by
  obtain ⟨w,hw,he⟩ := h.collect h₀ hn (by decide : 1 < 2)
    (fun z => by
      by_contra! h
      have hz : z ≠ 0 := by rintro rfl; omega
      exact absurd (ht z (hn.cover z hz (by omega))) (by omega))
    (.inr rfl) (by intro z hz hl; rw [show f.rootMultiplicity z = 1 by omega]; exact h.single _ le_rfl)
  exact ⟨_,w,div_ne_zero (neg_ne_zero.mpr h.jn) (by norm_num),hw,
    fun z hz => h.cubic (beq_iff_eq.mp (List.mem_filter.mp hz).2) (he z hz)⟩

end OneSixtyFive.Ten
end J2

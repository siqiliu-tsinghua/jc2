module

public import J2.Fourteen360.Depress
public import J2.Fourteen360.Terminal

/-! # Degree bounds from the width-four light arc -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Polynomial Residue

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

variable {β a b : K}

private theorem degree (hp : Bound (dir 1 0) P 21) :
    (pair P).natDegree ≤ 42 ∧ (triple P).natDegree ≤ 63 := by
  have hd (j : ℕ) : (slice P j).natDegree ≤ 21 := hp.slice_degree (by simp)
  have h₃ := hd 3
  have h₄ := hd 4
  have h₅ := hd 5
  have h₆ := hd 6
  rw [pair,triple]
  refine ⟨(natDegree_sub_le ..).trans (max_le ?_ ?_),
    (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)⟩
  · rw [mul_assoc,← map_ofNat C]
    exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add h₄ h₆))
  · rw [← map_ofNat C]
    apply (natDegree_C_mul_le ..).trans
    rw [natDegree_pow]
    omega
  · rw [mul_assoc,← map_ofNat C]
    apply (natDegree_C_mul_le ..).trans
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    omega
  · rw [mul_assoc,mul_assoc,← map_ofNat C]
    exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans
      (Nat.add_le_add h₅ (natDegree_mul_le.trans (Nat.add_le_add h₄ h₆))))
  · rw [← map_ofNat C]
    apply (natDegree_C_mul_le ..).trans
    rw [natDegree_pow]
    omega

theorem remove_x {p : Polynomial K} {k L : ℕ} (hp : (X^k*p).natDegree ≤ L) :
    p.natDegree ≤ L-k := by
  by_cases hn : p = 0
  · simp [hn]
  rw [natDegree_X_pow_mul _ hn] at hp
  omega

theorem Inverted.output_degree (h : Inverted 3 P δ A) (hβ : β ≠ 0) (hl : Light 24 P β a b c) :
    (pair (output 3 A)).natDegree ≤ 36 ∧ (triple (output 3 A)).natDegree ≤ 54 := by
  obtain ⟨u,hu⟩ := h.regular hβ hl
  have hv : Bound (axis 1) (widened A) (↑(6:ℕ)) :=
    reindex_y _ (by rw [axis1]; exact h.height)
  obtain ⟨hp,ht⟩ := depress hv u
  have hh := Fourteen360.degree hu
  have hm : pair (widened A) = X^6 * pair (output 3 A) ∧
      triple (widened A) = X^9 * triple (output 3 A) := by
    simp only [pair,triple,h.wide_slice (by decide : 0+3*6 = 18),
      h.wide_slice (by decide : 3+3*5 = 18),h.wide_slice (by decide : 6+3*4 = 18),
      h.wide_slice (by decide : 9+3*3 = 18)]
    constructor <;> ring
  rw [hp,ht,hm.1,hm.2] at hh
  exact ⟨remove_x hh.1,remove_x hh.2⟩

theorem src_moments (hv : Bound (dir 0 1) M 6) (b δ : K) :
    pair (src b δ M) = (pair M).comp (X+C b) ∧
    triple (src b δ M) = (triple M).comp (X+C b) := by
  have hs : Bound (axis 1) (shift b M) (↑(6:ℕ)) := by
    rw [axis1]
    exact hv.subst ((bound_x K _).add ((bound_C _ b).mono (by decide))) (bound_y K _)
  have he : Bound (axis 1) M (↑(6:ℕ)) := by rw [axis1]; exact hv
  have h := depress hs (C (δ/2))
  rw [translateY,along_C] at h
  rw [src,center,h.1,h.2]
  simp only [pair,triple,shift_x he,sub_comp,add_comp,mul_comp,ofNat_comp,pow_comp]
  norm_num

theorem Support.terminal_moments (h : Support 3 M) :
    pair M = X^32 * pair (Fourteen360.terminal 3 M) ∧
    triple M = X^48 * triple (Fourteen360.terminal 3 M) := by
  simp only [pair,triple,h.slice (by decide : 5*6 = 21+3*3),h.slice (by decide : 5*5 = 16+3*3),
    h.slice (by decide : 5*4 = 11+3*3),h.slice (by decide : 5*3 = 6+3*3)]
  constructor <;> ring

theorem Inverted.terminal_degree (h : Inverted 3 P δ A) (hβ : β ≠ 0) (hl : Light 24 P β a b c)
    {v : K} (hs : Support 3 (src v δ (output 3 A))) :
    (pair (terminal 3 (src v δ (output 3 A)))).natDegree ≤ 4 ∧
    (triple (terminal 3 (src v δ (output 3 A)))).natDegree ≤ 6 := by
  have hd := h.output_degree hβ hl
  have he := src_moments h.vertical v δ
  have hh : (pair (src v δ (output 3 A))).natDegree ≤ 36 ∧
      (triple (src v δ (output 3 A))).natDegree ≤ 54 := by
    simpa only [he.1,he.2,natDegree_comp,natDegree_X_add_C,mul_one] using hd
  rw [hs.terminal_moments.1,hs.terminal_moments.2] at hh
  exact ⟨remove_x hh.1,remove_x hh.2⟩

end J2.Fourteen360

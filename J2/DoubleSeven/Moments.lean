module

public import J2.DoubleSeven.Capped
public import J2.Moment.SecondOrder
public import J2.Residue.TiltedMoment

/-! # The ordinary residue vanishes and the first moment has only one possible row -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
open TwoTwentyEight

namespace Twin

theorem early (h : Twin P Q R f J) (hi : i < 4) :
    entry R i 39 = 0 ∧ ∀ T, Table P (y K*Q) T 40 61 5 → entry T i 39 = 0 := by
  obtain ⟨Z,t⟩ := h.clear
  obtain ⟨A,a,he⟩ := t.profile h (i := i) (l := 7) (by omega) (by omega) (by decide)
  have hu : span K^7*A = 0 := by
    by_contra hn
    have ht := natDegree_le_of_dvd (dvd_mul_right (span K^7) A) hn
    rw [natDegree_pow,span_degree] at ht
    have hh := a.degree
    omega
  refine ⟨by rw [← he,hu,coeff_zero],?_⟩
  intro T s
  have hi' : Table P (y K^1*Q) T 40 (1+60) 5 := by rwa [pow_one]
  have ha := a.moment hi' (by decide) (by rw [natDegree_pow,span_degree]) den_monic
    h.quiet t.relation (by omega) (by rw [hu,natDegree_zero]; decide)
  rw [← ha,hu,coeff_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem reversed (h : Twin P Q R f J) :
    Source (invert 5 40 P) (invert 5 60 Q) 192 288 2 :=
  h.table.source h.source (by decide) rfl rfl

theorem ordinary (h : Twin P Q R f J) (i : ℕ) : entry R i 39 = 0 := by
  rcases lt_trichotomy i 4 with he|rfl|hl
  · exact (h.early he).1
  · exact h.cancel
  by_contra hn
  have hs := h.table.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at hs
  have hv := (h.table.reverse 500).global_weight (i := 105-i)
    (by decide) (by omega) (by rw [h.table.reverse_entry (i := i) (by omega)]; exact hn)
    h.reversed (by decide)
  omega

theorem reverse_zero (h : Twin P Q R f J) (i : ℕ) :
    entry (invert 5 60 R) i 39 = 0 := by
  by_cases hi : i ≤ 105
  · rw [h.table.reverse_entry (i := 105-i) (by omega),h.ordinary]
  by_contra hn
  have hu := h.table.numerator.invert_level _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at hu
  omega

theorem later (h : Twin P Q R f J) (s : Table P (y K*Q) T 40 61 5) (hi : 4 < i) :
    entry T i 39 = 0 := by
  by_contra hn
  have hs := s.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at hs
  have hg := s.reverse 500
  have hin : invert 5 61 (y K*Q) = y K*invert 5 60 Q := by
    simpa using h.table.invert_moment 1
  rw [hin] at hg
  have ht : Moment.Order (invert 5 40 P) (invert 5 60 Q) 192 288 2 := by
    obtain ⟨u,hu⟩ := h.reversed
    rw [Moment.Order,hu]
    exact dvd_mul_left _ _
  have hv := Moment.second_order (i := 110-i) (h.table.reverse 500) hg (by decide)
    (show Moment.Ratio _ _ 192 288 2 from by simpa using (ht.power 1).as_ratio)
    (by decide) (by omega) (by omega) (fun _ _ => h.reverse_zero _)
  rw [s.reverse_entry (i := i) (by omega)] at hv
  exact hn hv

end Twin

theorem Twin.live (h : Twin P Q R f J) (s : Table P (y K*Q) T 40 61 5) :
    entry T 4 39 ≠ 0 := by
  obtain ⟨Z,t⟩ := h.clear
  obtain ⟨A,a,he⟩ := t.profile h (i := 4) (l := 6) (by decide) (by decide) (by decide)
  have e : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  have hn : A ≠ 0 := fun hA => (t.units h e).1
    (by rw [Profile.value a (by decide) e,hA,eval_zero,mul_zero])
  have hd : (span K^6*A).natDegree = 12 := by
    have hh := a.degree
    have ht : (span K^6*A).natDegree ≠ 13 := by
      intro hu
      apply leadingCoeff_ne_zero.mpr (mul_ne_zero (span_monic.pow 6).ne_zero hn)
      rw [← coeff_natDegree,hu,he,h.cancel]
    have hv := natDegree_le_of_dvd (dvd_mul_right _ A)
      (mul_ne_zero (span_monic.pow 6).ne_zero hn)
    rw [natDegree_pow,span_degree] at hv
    omega
  have hi' : Table P (y K^1*Q) T 40 (1+60) 5 := by rwa [pow_one]
  have ha := a.moment hi' (by decide) (by rw [natDegree_pow,span_degree]) den_monic
    h.quiet t.relation (by decide) (by omega)
  rw [← ha,show 13-1 = (span K^6*A).natDegree from hd.symm,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (mul_ne_zero (span_monic.pow 6).ne_zero hn)

theorem Twin.first_moment (h : Twin P Q R f J) :
    ∃ T, Table P (y K*Q) T 40 61 5 ∧ entry T 4 39 ≠ 0 ∧
      ∀ i, i ≠ 4 → entry T i 39 = 0 := by
  obtain ⟨T,s⟩ := table h.table.monic (by decide) (by decide : 0 < 5) h.table.first
    (n := 61) ((bound_y K _).mul h.table.second)
  refine ⟨T,s,h.live s,?_⟩
  intro i hi
  rcases hi.lt_or_gt with hl|hl
  · exact (h.early hl).2 _ s
  exact h.later s hl

end J2.DoubleSeven

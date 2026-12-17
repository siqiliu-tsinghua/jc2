module

public import J2.SixteenFive.Side

/-! # Equality and summation of the eleven weighted simple residues -/

@[expose] public section
noncomputable section
namespace J2.SixteenFive
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J δ : K} {f g A B T L : K[X]} {m n i j l k : ℕ}
open scoped Classical
variable [CharZero K] [IsAlgClosed K]

/-- The correction is the sum of eleven equal terms, each weighted
by the sixth power of its position. -/
structure Correction (P Q : Plane K) (f : K[X]) (J u δ : K) : Prop where
  square : 60*δ^2 = -(J/11/u^5)
  read : ∀ {z v : K}, z ≠ 0 → f.IsRoot z →
    Value (center z P) (center z (y K^6*Q)) 2 100 6 v → 11*v = u*δ

namespace Model
variable (h : Model P Q f J u)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem mem : (0:K) ∈ f.roots.toFinset :=
  (GD.root_mem h.monic.ne_zero).mpr (by rw [h.zero]; decide)

omit [IsAlgClosed K] [CharZero K] in
theorem order (hz : z ∈ f.roots.toFinset.erase 0) : f.rootMultiplicity z = 1 :=
  h.side z (Finset.mem_erase.mp hz).1
    ((GD.root_mem h.monic.ne_zero).mp (Finset.mem_erase.mp hz).2)

omit [CharZero K] in
theorem count : (f.roots.toFinset.erase 0).card = 11 := by
  have hc := GD.degree_sum f
  rw [h.degree,← Finset.add_sum_erase _ _ h.mem,h.zero,
    Finset.sum_congr rfl (fun z hz => h.order hz),Finset.sum_const,smul_eq_mul,mul_one] at hc
  omega

theorem correction (hv : AtIndex P (y K^6*Q) 32 100 6 v) :
    ∃ δ, Correction P Q f J u δ := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by rw [h.count]; decide :
    0 < (f.roots.toFinset.erase 0).card)
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hz
  obtain ⟨w,_,hw⟩ := hv.root_sum (r := 2) (m := 16) (c := 1)
    (by simpa using h.first) one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hr := (mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp hm)
  have hv' := hw z hr
  rw [h.order hz] at hv'
  refine ⟨11*w z/u,(h.simple hn (h.order hz) hv').2 rfl rfl,?_⟩
  intro a v ha he hv
  have hx := Cover.agree h.leftChar (h.rightChar.weight (by decide) 6) (by decide)
    (a := 2) (by decide) (by decide) (by decide) (by decide) hn
    ((h.power ha he).trans (h.power hn hr).symm) hv' hv
  rw [← hx,mul_div_cancel₀ _ h.unit]

theorem combine (hc : Center P Q u J T) (hd : Correction P Q f J u δ)
    (hj : j ≤ 6) (hi : 2*i ≤ 6+j) (hv : AtIndex P (y K^j*Q) 32 100 i v) :
    v = if 2*i = 6+j then u*(T.coeff i + (if j = 6 then δ else 0)) else 0 := by
  obtain ⟨w,hs,hw⟩ := hv.root_sum (r := 2) (m := 16) (c := 1)
    (by simpa using h.first) one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  have hz := hw 0 ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.zero]; decide))
  rw [h.zero] at hz
  have h₀ := hc.value hj hi (v := w 0) (by simpa [center] using hz)
  rw [← hs,← Finset.add_sum_erase _ w h.mem,h₀]
  have hl (t : K) (ht : t ∈ f.roots.toFinset.erase 0) :
      f.IsRoot t ∧ Value (center t P) (center t (y K^j*Q)) 2 100 i (w t) := by
    have hr := (rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.order ht]; decide)
    exact ⟨hr,by simpa only [h.order ht] using hw t hr⟩
  by_cases hi' : i = 6
  · have hj' : j = 6 := by omega
    subst i j
    have he : (∑ t ∈ f.roots.toFinset.erase 0, w t) = u*δ := by
      apply mul_left_cancel₀ (show (11:K) ≠ 0 by norm_num)
      rw [Finset.mul_sum,Finset.sum_congr rfl (fun t ht =>
        hd.read (Finset.mem_erase.mp ht).1 (hl t ht).1 (hl t ht).2),
        Finset.sum_const,h.count,nsmul_eq_mul]
      norm_num
    rw [he,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,mul_add]
  rw [Finset.sum_eq_zero (fun t ht => (h.simple (Finset.mem_erase.mp ht).1
    (h.order ht) (hl t ht).2).1 (by omega)),add_zero]
  split
  · rw [ite_eq_right (by omega),add_zero]
  rfl

end Model

end J2.SixteenFive

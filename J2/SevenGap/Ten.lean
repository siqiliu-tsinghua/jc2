module

public import J2.TwoTen.Ten.Local
public import J2.MomentOrder.Centered
public import J2.Residue.ReadZoom

/-! # The first two moments at the two conjugate quintuple descendants -/

@[expose] public section
noncomputable section
namespace J2.SevenGap
open Polynomial Poles Residue Moment

open TwoTen.Ten

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q G : Plane K} {z b a J v : K} {i : ℕ}

theorem only (g : Poles.Face 3 5 6 2 12 P Q (X^10*(X+C z)^2) J) (hz : z ≠ 0)
    (hi : i ≤ 7) (hv : AtIndex Q (G*P^2) 60 100 i v) :
    Value Q (G*P^2) 50 100 i v := by
  have he : border Q = C (1:K)*((X-C 0)^50*(X-C (-z))^10) := by
    rw [g.second,map_one,one_mul,map_zero,sub_zero,map_neg,sub_neg_eq_add,mul_pow,← pow_mul,← pow_mul]
  have hj : PowerSource Q (G*P^2) 30 36 2 := ⟨P,18,2,dvd_mul_left _ _,rfl,g.source.swap⟩
  have hh := AtIndex.only (k := 50) (l := 10) hv (by decide) (by decide) (by omega)
    one_ne_zero (Ne.symm (neg_ne_zero.mpr hz)) he hj (by decide) (by omega)
  simpa only [center,map_zero,add_zero,subst_id] using hh

omit [CharZero K] [IsAlgClosed K] in
theorem fifth (s : Stage P Q z b) (ha : a = b ∨ a = -b)
    (hv : Value (center a (right Q)) (center a (left P^2)) 25 40 1 v) : v = 0 := by
  have t := s.term _ ha
  have hd : x K^30 ∣ zoom 1 3 (center a (left P^2)) := by
    rw [map_pow,map_pow,zoom_eq (m := 15) t.first,mul_pow,← pow_mul]
    exact dvd_mul_right _ _
  by_contra hn
  exact absurd (hv.zoom_min hn (by decide) t.ap t.bp t.second hd (by decide)) (by decide)

omit [IsAlgClosed K] in
theorem pair_early (s : Stage P Q z b) (hz : z ≠ 0) (hi : i ≤ 6)
    (hv : Value Q (P^2) 50 100 i v) : v = 0 := by
  have hd : x K^60 ∣ zoom 1 2 (P^2) := by
    rw [map_pow,zoom_eq (m := 30) s.tie.first,mul_pow,← pow_mul]
    exact dvd_mul_right _ _
  by_contra hn
  have hm := hv.zoom_min hn (by decide) s.tie.ap s.tie.bp s.tie.second hd (by decide)
  obtain rfl : i = 6 := by omega
  have hh : AtIndex (right Q) (left P^2) (25+25) 40 1 v :=
    hv.next_power (by decide) s.tie.ap s.tie.bp s.tie.first s.tie.second rfl (by decide)
  have hb : b ≠ -b := fun he => s.nz (by linear_combination he/2)
  have he : border (right Q) = C ((z^2)^5)*((X-C b)^25*(X-C (-b))^25) := by
    rw [s.second,pair,mul_pow (C (z^2)),← pow_mul,mul_pow,← map_pow,map_neg,sub_neg_eq_add]
  obtain ⟨u,w,hu,hw,rfl⟩ := hh.split (by decide) (by decide) (by decide)
    (pow_ne_zero 5 (pow_ne_zero 2 hz)) hb he
  exact hn (by rw [fifth s (.inl rfl) hu,fifth s (.inr rfl) hw,add_zero])

theorem ten (h : Poles.Face 3 5 6 2 12 P Q (X^2*(X-C z)^10) J) (hz : z ≠ 0)
    (ht : (∀ i ≤ 6, ∀ v, AtIndex Q (P^2) 60 100 i v → v = 0) →
      ∀ j ≤ 1, AtIndex Q (y K^j*P^2) 60 100 7 0) : False := by
  have hc := h.translate z
  rw [mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm] at hc
  obtain ⟨b,s⟩ := stage_face hc hz
  have hm : (border Q).Monic := by rw [h.second]; exact h.monic.pow _
  have hd : (border Q).natDegree = 60 := by rw [h.second,natDegree_pow,h.degree]
  have hl (i : ℕ) (hi : i ≤ 6) (v : K) (hv : AtIndex Q (P^2) 60 100 i v) : v = 0 := by
    obtain ⟨B,R,hr,he⟩ := hv
    have hu : AtIndex (center z Q) (1*center z P^2) 60 100 i v := by
      rw [one_mul,← map_pow]
      exact ⟨_,_,hr.shift z,(shift_entry hr.low (by decide) _ _).trans he⟩
    exact pair_early s hz hi (by simpa only [one_mul] using only hc hz (by omega) hu)
  have hu (j : ℕ) (hj : j ≤ 1) :
      Value (center z Q) (y K^j*center z P^2) 50 100 7 0 := by
    have hx := MomentOrder.centered_test (by decide) (by decide) hm hd
      (fun p hp => ht hl p (show p ≤ 1 by omega)) z (d := j)
    rw [map_pow] at hx
    exact only hc hz (by decide) hx
  exact s.distinguish hz (s.even (by simpa using hu 0 (by decide)))
    (s.weighted (by simpa using hu 1 le_rfl)) rfl

end J2.SevenGap

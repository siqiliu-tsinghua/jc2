module

public import J2.MomentLimit.Proportion

/-! # Light slopes at a common root of two coprime powers -/

@[expose] public section
noncomputable section
namespace J2.MomentLimit
open Polynomial Residue Light

variable {K : Type*} [Field K] {P Q W : Plane K}
    {r s k d a b E F n m : ℕ}

/-- At zero the cyclic congruence holds even for a monomial layer. -/
private theorem zero_class (hp : Starts P k)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    (col (front P k a b)).rootMultiplicity 0 ≡ k [MOD b] := by
  have hn := hp.front_height ha b
  have hne : col (front P k a b) ≠ 0 := profile_ne (homogeneous_face _ _ _)
    (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; omega) hn.nonzero
  rw [row_order_zero]
  have hm := coeff_natTrailingDegree_ne_zero.mpr hne
  generalize (col (front P k a b)).natTrailingDegree = l at hm ⊢
  obtain ⟨u,hu,rfl⟩ := profile_hit (i := 1) hm
  have hh := (mem_face_iff.mp hu).2
  rw [wt_inward,neg_inj] at hh
  have he : b*u 0+a*u 1 = a*k := by exact_mod_cast hh
  have hle := hn.bound _ hu
  rw [wt_axis] at hle
  apply (Nat.modEq_iff_dvd' (by omega : u 1 ≤ k)).mpr
  apply hc.symm.dvd_of_dvd_mul_left
  rw [Nat.mul_sub,← he,Nat.add_sub_cancel]
  exact dvd_mul_right _ _

/-- Cancel the exterior exponent from both the integral-pole test and
the orbit condition. At zero both cyclic congruences are needed. -/
private theorem reduce_hit (hr : 0 < r) (hk : 0 < k) (hrs : r.Coprime s)
    (hb : 0 < b) (hc : b*1 < a) (hab : a.Coprime b)
    (hl : a*(r*k) < b*(d*(r*k))) (hn : 0 < n) (hn' : n < r*k)
    (ho : b*n ≤ r*k ∨ (n ≡ r*k [MOD b] ∧ m ≡ s*k [MOD b]))
    (he : s*k*n = r*k*m)
    (hd : b*(d*(r*k))-a*(r*k) ∣ (a-b*1)*n) : GD.lightTest (d*k) 1 k = true := by
  rw [mul_right_comm s,mul_right_comm r] at he
  have he' := Nat.mul_right_cancel hk he
  obtain ⟨u,rfl⟩ := hrs.dvd_of_dvd_mul_left (show r ∣ s*n by rw [he']; exact dvd_mul_right _ _)
  have hmu : m = s*u := Nat.mul_left_cancel hr (he'.symm.trans (mul_left_comm s r _))
  subst m
  have hu := Nat.pos_of_mul_pos_left hn
  have hu' := Nat.lt_of_mul_lt_mul_left hn'
  have hm : b*u ≤ k ∨ u ≡ k [MOD b] := by
    rcases ho with hh|⟨hx,hy⟩
    · rw [mul_left_comm] at hh
      exact .inl (Nat.le_of_mul_le_mul_left hh hr)
    · right
      apply (Nat.modEq_iff_dvd' hu'.le).mpr
      have hx' := (Nat.modEq_iff_dvd' hn'.le).mp hx
      have hy' := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left s hu'.le)).mp hy
      rw [← Nat.mul_sub] at hx' hy'
      simpa [Nat.gcd_mul_right,hrs.gcd_eq_one] using Nat.dvd_gcd hx' hy'
  have hbk : b ≤ k := by
    rcases hm with h|h
    · exact (Nat.le_mul_of_pos_right b hu).trans h
    · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hu') ((Nat.modEq_iff_dvd' hu'.le).mp h)).trans
        (Nat.sub_le k u)
  rw [mul_left_comm d r,mul_left_comm b r,mul_left_comm a r] at hl hd
  rw [← Nat.mul_sub,mul_left_comm (a-b*1) r] at hd
  exact GD.light_hit hb hc (Nat.lt_of_mul_lt_mul_left hl) hab hbk hu hu' hm
    (Nat.dvd_of_mul_dvd_mul_left hr hd)

variable [CharZero K] [IsAlgClosed K]

theorem reduced_light (hp : Starts P (r*k)) (hq : Starts Q (s*k))
    (hr : 0 < r) (hk : 0 < k) (hrs : r.Coprime s) (hd : 1 < d)
    (hE : E = d*(r*k)) (hF : F = d*(s*k))
    (hj : localJac E F P Q = x K^(E+F-1)*W) (hn : (border W).eval 0 ≠ 0)
    (ht : GD.lightTest (d*k) 1 k = false) :
    ∃ U, Shifts 1 1 E (r*k) P P U U ∧ Starts U (r*k) ∧ Deep d E U := by
  have hm := Nat.mul_pos hr hk
  suffices ∃ U, Shifts 1 1 E (r*k) P P U U ∧ Starts U (r*k) ∧
      Bound (inward E (r*k:ℕ)) U (-((E:ℤ)*↑(r*k:ℕ))) by
    obtain ⟨U,path,hu,hb⟩ := this
    have hw := weaken (u := d) (v := 1) hb hm (by rw [one_mul,hE])
    rw [Nat.cast_one,← Nat.cast_mul,← hE] at hw
    exact ⟨U,path,hu,hw⟩
  apply GD.unit_until_of hp hm (hE ▸ Nat.mul_lt_mul_of_pos_right hd hm) hj hn le_rfl
  intro U V T a b hu hv hj' hn' hs hw ha hb hco cut hgt z hz hle hdv
  have hq' : Starts V (s*k) := ⟨by rw [hv]; exact hq.ne,by rw [hv]; exact hq.ord⟩
  have he := (joint_front hu hq' hm hd hE hF hj' hn' ha hb cut hw).2 z
  rw [hE] at cut hdv
  have hh := reduce_hit hr hk hrs hb hgt hco cut hz hle (by
    by_cases h : z = 0
    · subst z
      exact .inr ⟨zero_class hu ha hb hco,zero_class hq' ha hb hco⟩
    · exact .inl (((hs.column_gaps hco).order_bound h).trans_eq (hs.degree hb))) he hdv
  simp [ht] at hh

end J2.MomentLimit

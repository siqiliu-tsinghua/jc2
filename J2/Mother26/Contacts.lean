module

public import J2.Mother26.Normal
public import J2.Approx.Scale
public import J2.Approx.Other
public import J2.GD.Orders

/-! # Lower bounds for the first error of a square approximation -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f g : K[X]} {a w z J : K} {i : ℕ}

theorem Pair.light (h : Pair P Q f z J) (hz : f.rootMultiplicity w = 1)
    (hr : PowerRow 2 P i g) (hi : i ≤ 6) : 1 ≤ g.rootMultiplicity w := by
  have hp : Starts (center w P) 2 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,hz])
  have hq : Starts (center w Q) 3 := row_center_starts
    (h.second.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.second,order_pow h.monic.ne_zero,hz])
  have he : ∃ T, PowerContact 2 P w 2 6 1 T := by
    apply PowerContact.of_partner hp hq (c := 3) (E := 18) (F := 12) (J := -J)
      _ (neg_ne_zero.mpr h.jn) rfl rfl (by decide) (by decide) (by decide +kernel)
    have hh := h.centered w
    norm_num [localJac] at hh ⊢
    linear_combination -hh
  obtain ⟨U,hu⟩ := he
  have := hu.order (m := 1) hr (by decide) (by decide) (by decide)
  omega

theorem Pair.error (h : Pair P Q f z J) (hr : PowerRow 2 P i g) (hi : i ≤ 6) :
    24 ≤ g.natDegree ∧ (i < 6 → 26 ≤ g.natDegree) := by
  classical
  have hm (w : K) (hw : w^2 = z^2) :
      10 ≤ g.rootMultiplicity w ∧ (i < 6 → 11 ≤ g.rootMultiplicity w) := by
    have h₀ : PowerContact 2 P w 22 1 2 (center w P) :=
      ⟨(h.chart (h.roots w hw) (by decide)).first,(h.terminal hw).first,fun v => v.at_center _⟩
    have := h₀.order (m := 11) hr (by decide) (by decide) (by decide)
    omega
  have hu (w : K) (hw : w^2 ≠ z^2) : f.rootMultiplicity w ≤ g.rootMultiplicity w := by
    have := h.rest w hw
    by_cases he : f.rootMultiplicity w = 1
    · rw [he]; exact h.light he hr hi
    omega
  constructor
  · have hn := mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero z) (X_sub_C_ne_zero (-z))) hr.nz
    have hd : f ∣ (X-C z)*(X-C (-z))*g := by
      apply GD.dvd_of_orders h.monic.ne_zero
      intro w
      rw [rootMultiplicity_mul hn,rootMultiplicity_mul
        (mul_ne_zero (X_sub_C_ne_zero z) (X_sub_C_ne_zero (-z)))]
      by_cases hw : w^2 = z^2
      · rw [h.roots w hw]
        have := (hm w hw).1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with rfl|rfl <;>
          simp only [rootMultiplicity_X_sub_C,↓reduceIte] <;> omega
      have := hu w hw
      omega
    have hc := (natDegree_le_of_dvd hd hn).trans (natDegree_mul_le.trans
      (Nat.add_le_add_right natDegree_mul_le _))
    rw [h.degree,natDegree_X_sub_C,natDegree_X_sub_C] at hc
    omega
  intro hi'
  rw [← h.degree]
  apply natDegree_le_of_dvd _ hr.nz
  apply GD.dvd_of_orders h.monic.ne_zero
  intro w
  by_cases hw : w^2 = z^2
  · rw [h.roots w hw]; exact (hm _ hw).2 hi'
  exact hu w hw

theorem Frame.light (h : Frame P Q f a J) (hr : PowerRow 2 P i g) (hi : i ≤ 17) :
    6 ≤ g.rootMultiplicity 0 := by
  have hp : Starts (center 0 P) 12 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,h.axis])
  obtain ⟨U,path,hs,hb⟩ := GD.unit_until (E := 32) (F := 48) (c := 2) (L := 30)
    hp (by decide) (by decide) ((h.centered 0).trans (mul_comm _ _)) (by simpa using h.jn)
    (by decide) (by decide +kernel)
  have := hr.order (m := 6) (by decide) (by decide) path hs hb (by decide)
  omega

theorem Frame.heavy (h : Frame P Q f a J) (hr : PowerRow 2 P i g) (hi : i ≤ 17) :
    24 ≤ g.rootMultiplicity a ∧ (i < 17 → 26 ≤ g.rootMultiplicity a) := by
  obtain ⟨H,z,s⟩ := h.resolve
  have hc := h.chart h.root (by decide)
  have e : PowerContact 2 P a 52 1 2 (center a P) :=
    ⟨hc.first,s.tie.first,fun v => v.at_center _⟩
  rcases e.order (m := 26) hr (by decide) (by decide) (by decide) with ht|ht
  · omega
  by_contra! hn
  obtain ⟨_,hd,⟨c,hc',he⟩,_⟩ := s.split.normalized s.tie
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  have hpn : p ≠ 0 := fun hz => hc' (by rw [← hp,hz];simp)
  obtain ⟨u,L,hu,hl,he'⟩ := e.descend (m := 26) hr (by decide) (by decide) (by decide)
    (by omega) ((natDegree_C_mul hpn).trans hd) (by rw [he,mul_pow,← map_pow C p,hp])
  obtain ⟨α,β,B,hα,_,hh⟩ := s.child hc
  have hh' := hh.error (hu.scale (by decide) hα) (by omega)
  rw [natDegree_C_mul hα] at hh'
  omega

end J2.Mother26

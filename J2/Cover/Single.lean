module

public import J2.Cover.Orbit
public import J2.Path.Crossing
public import J2.Poles.Gather

/-! # A single large orbit and isolation of a specified residue coefficient -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H R : Plane K} {f : Polynomial K} {z J : K}
  {g r s M B u v D c k l γ i N : ℕ}

theorem Cover.other_orbits (h : Branch P Q H z g r s M B u v D c k)
    (hc : D < c*(l+1))
    (hs : ∀ p ∈ (Sieve.Edge.mk M B u v D c k).corners r s, p.2.sum ≤ k+l) :
    (∀ a : K, a^v = z^u → (GD.unitLeading (col H)).rootMultiplicity a = k) ∧
    ∀ a : K, a^v ≠ z^u → (GD.unitLeading (col H)).rootMultiplicity a ≤ l := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hd := hs _ (h.corners ho hz)
  rw [Opposite.masses_total] at hd
  constructor
  · intro a ha
    have hn : a ≠ 0 := by
      rintro rfl
      rw [zero_pow h.edge.pos.ne'] at ha
      exact pow_ne_zero _ h.root_ne ha.symm
    rw [hh.order hn,ha,hz]
  intro a ha
  by_cases hn : a = 0
  · subst a
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ((Cover.positive_zero h).2.trans_lt hc))
  rw [hh.order hn]
  have ht := Cover.two_orders hh.ne ha
  omega

theorem Cover.single (h : Branch P Q H z g r s M B u 1 D c k)
    (hc : D < c*(l+1))
    (hs : ∀ p ∈ (Sieve.Edge.mk M B u 1 D c k).corners r s, p.2.sum ≤ k+l) :
    (GD.unitLeading (col H)).rootMultiplicity (z^u) = k ∧
    ∀ a : K, a ≠ z^u → (GD.unitLeading (col H)).rootMultiplicity a ≤ l := by
  obtain ⟨ht,hl⟩ := Cover.other_orbits h hc hs
  exact ⟨ht _ (pow_one _),by simpa using hl⟩

theorem Poles.Data.isolate_multiple {G W : Plane K} (h : Poles.Data r s D c B γ P Q R f J)
    (hw : Piece P (G*Q) P W (r*B) N)
    (hz : f.rootMultiplicity z = k) (hn : z ≠ 0) (hk : 0 < k) (h₀ : 0 < f.rootMultiplicity 0)
    (hl : ∀ a : K, a ≠ z → f.rootMultiplicity a ≤ l)
    (hi : i+2*(r*D) < N)
    (ht : ∀ j : ℕ, 0 < j → j ≤ l → c*j ≤ D ∧
      ((↑(r*D:ℕ):ℤ)+i-↑(s*D:ℕ))*↑(r*j:ℕ) < ↑(r*D:ℕ)) :
    Value (center z P) (center z (G*Q)) (r*k) N i (entry W i (r*B-1)) := by
  have hr : 0 < r := Nat.lt_trans (by decide) h.left
  obtain ⟨w,hw,hv⟩ := hw.gather h.first h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp h₀) hr (by omega : i < N)
    (xs := [z]) (by simp [hn.symm]) (by intro a ha; rw [List.mem_singleton.mp ha,hz]; exact hk)
    (by
      intro a ha hne
      obtain ⟨h₁,h₂⟩ := ht _ ha (hl a (by simpa using hne))
      rintro v ⟨U,V,hp,hb,he⟩
      by_contra hn
      apply not_le_of_gt h₂
      apply hp.power_weight (Nat.mul_pos hr ha) hb hi (he.trans_ne hn) ((h.source.multiple G).centered a)
      exact_mod_cast (show c*(r*f.rootMultiplicity a) ≤ r*D by
        rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h₁))
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hw
  simpa only [hw,hz] using hv z (by simp)

theorem Poles.Data.isolate_below (h : Poles.Data r s D c B γ P Q R f J)
    (hz : f.rootMultiplicity z = k) (hn : z ≠ 0) (hk : 0 < k) (h₀ : 0 < f.rootMultiplicity 0)
    (hl : ∀ a : K, a ≠ z → f.rootMultiplicity a ≤ l)
    (hi : i+2*(r*D) < N)
    (ht : ∀ j : ℕ, 0 < j → j ≤ l → c*j ≤ D ∧
      ((↑(r*D:ℕ):ℤ)+i-↑(s*D:ℕ))*↑(r*j:ℕ) < ↑(r*D:ℕ)) :
    Value (center z P) (center z Q) (r*k) N i (entry R i (r*B-1)) := by
  have hh : Piece P (1*Q) P R (r*B) N := by simpa using h.table.forward N
  simpa only [one_mul] using h.isolate_multiple hh hz hn hk h₀ hl hi ht

end J2

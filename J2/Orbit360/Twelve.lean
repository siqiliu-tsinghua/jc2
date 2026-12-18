module

public import J2.Orbit360.Mother
public import J2.IntegralAxis.Lower
public import J2.Double.Normalize

/-! # The common twelvefold column with at most two heavy points -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K] [IsAlgClosed K]

theorem orders (h : Branch P Q H z 72 r 5 60 12 6 1 12 5 k) (hk : 4 ≤ k)
    (hc : ((Sieve.Edge.mk 60 12 6 1 12 5 k).corners r 5).all (fun t =>
      t.2.all fun i => decide (i ≤ 2 ∨ i = k)) = true) :
    let f := GD.unitLeading (col H)
    f.rootMultiplicity 0 = 2 ∧ f.rootMultiplicity (z^6) = k ∧
    ∃ b : K, z^6 ≠ b ∧ ∀ t, t ≠ z^6 → f.rootMultiplicity t ≤ 2 ∨
      f.rootMultiplicity t = k ∧ t = b := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    rw [GD.unit_order h.col_ne]
    have := h.col_zero
    omega
  have hd := ht.order_zero
  rw [h₀] at hd
  have hw (t : K) (hu : 2 < L.rootMultiplicity t) : L.rootMultiplicity t = k := by
    have hm := (Opposite.masses_mem _).mpr ⟨t,(GD.root_mem ht.ne).mpr
      (by omega : 0 < L.rootMultiplicity t),rfl⟩
    exact (of_decide_eq_true (List.all_eq_true.mp hp _ hm)).resolve_left hu.not_ge
  refine ⟨h₀,by rw [ht.order (pow_ne_zero _ h.root_ne),pow_one,hz],?_⟩
  by_cases he : ∃ b : K, z^6 ≠ b ∧ 2 < L.rootMultiplicity b
  · obtain ⟨b,hb,hb'⟩ := he
    refine ⟨b,hb,fun t hu => ?_⟩
    by_cases hn : t = 0
    · left; rw [hn,h₀]
    rw [ht.order hn,pow_one]
    rcases le_or_gt (L.rootMultiplicity t) 2 with hm|hm
    · exact .inl hm
    refine .inr ⟨hw _ hm,?_⟩
    by_contra hne
    have ht' := three_orders ht.ne hu hne hb
    rw [hz,hw _ hm,hw _ hb'] at ht'
    omega
  refine ⟨0,pow_ne_zero _ h.root_ne,fun t hu => .inl ?_⟩
  by_cases hn : t = 0
  · rw [hn,h₀]
  rw [ht.order hn,pow_one]
  exact le_of_not_gt (fun hh => he ⟨t,hu.symm,hh⟩)

theorem lower (h : Data r 5 12 5 12 7 P Q R f J) (hz : f.rootMultiplicity 0 = 2) :
    ∃ U V, Face r 5 12 5 12 U V f J ∧ Level (dir 1 1) U (r*12) ∧ Level (dir 1 1) V 60 := by
  have ht := IntegralAxis.upper h.toFace (by decide) (by omega) (by omega) (by decide)
  obtain ⟨U,V,hu,_,_,hl,hr⟩ := ht.lower (by decide : 1 ≤ 7) h.table.first
    (w := dir 0 0) (by simp [dir]) (d := 0) (e := 0)
    (by intro t _; simp [wt_dir]) (by intro t _; simp [wt_dir])
  refine ⟨U,V,⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    hu.first,hu.second,h.jn,?_⟩,hl,hr⟩
  simpa only [mul_one,← add_mul] using hu.equation

omit [CharZero K] in
theorem single (h : Table P Q R (r*12) n 1)
    (hp : border P = f^r) (hm : f.Monic) (hd : f.natDegree = 12)
    (hz : z ≠ 0) (h₀ : f.rootMultiplicity 0 = 2)
    (hk : f.rootMultiplicity z = k) (hr : 0 < r) (hu : 0 < k)
    (hi : i < N) (hg : n < i+(r*12-1))
    (hs : ∀ t, t ≠ z → 0 < f.rootMultiplicity t →
      Silent P Q r (f.rootMultiplicity t) N i t) :
    Value (center z P) (center z Q) (r*k) N i 0 := by
  have he : entry R i (r*12-1) = 0 := by
    by_contra hh
    have hw := h.numerator _ (MvPolynomial.mem_support_iff.mpr hh)
    rw [wt_dir,idx_left,idx_right] at hw
    omega
  obtain ⟨w,hw,h₁⟩ := (h.forward N).gather hp hm hd
    ((rootMultiplicity_pos hm.ne_zero).mp (by omega)) hr hi
    (xs := [z]) (by simp [hz.symm])
    (by intro t ht; rw [List.mem_singleton.mp ht,hk]; exact hu) (fun t ht hn => hs t (by simpa using hn) ht)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,he] at hw
  simpa only [hw,hk] using h₁ z (by simp)

end J2.Orbit360

module

public import J2.Integral364.Ratio

/-! # Exclusion of the degree 364 integral triple on the double cover -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

variable [IsAlgClosed K]

theorem paired (h : Data 3 4 13 11 13 15 P Q R f J)
    (ho : Orbits f L 2 1) (hl : Opposite.masses L = [3,3])
    (hp : Cover.Character 13 2 39 P) (hq : Cover.Character 13 2 52 Q) : False := by
  obtain ⟨v,hs,hv⟩ := samples h ho hl hp hq
  have hc : L.roots.toFinset.card = 2 := by
    have ht := Opposite.masses_sum L (fun _ => 1)
    simpa [hl] using ht.symm
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
  have hg : group L 3 = {a,b} := by
    rw [← he]
    apply Finset.filter_true_of_mem
    intro z hz
    have hh := (Opposite.masses_mem L).mpr ⟨_,hz,rfl⟩
    simpa [hl] using hh
  have hn (z : K) (hz : z ∈ L.roots.toFinset) : z ≠ 0 := by
    rintro rfl
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hz))
  have hf := shape ho hl h.monic hab hg
  have ha : a ∈ L.roots.toFinset := by simp [he]
  have hb : b ∈ L.roots.toFinset := by simp [he]
  obtain ⟨S,hS⟩ := h.clock
  apply units_differ (hn a ha) (hn b hb) (scalar_pair ho hl h.monic h.degree hS hf)
  obtain ⟨z,hz,hu⟩ := hv a ha
  obtain ⟨t,ht,hw⟩ := hv b hb
  rw [read_amp hf hz] at hu
  rw [show pair a b = pair b a by unfold pair; rw [mul_comm]] at hf
  rw [read_amp hf ht] at hw
  simp [he,hab] at hs
  exact quotient (hn b hb) hab h.jn hs hu hw

theorem exclude (g : Branch P Q H z 91 3 4 78 13 13 2 13 11 3) : False := by
  obtain ⟨P,Q,R,J,h,hp,hq⟩ := Cover.full g (γ := 15) rfl rfl
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have ht := g.column_positions ho
  obtain ⟨hl,hu⟩ := Cover.positive_zero g
  have hh := ht.order_zero
  rw [show 13-2*L.natDegree = 1 by omega] at ht
  have hx := g.corners ho hz
  have test : ((Sieve.Edge.mk 78 13 13 2 13 11 3).corners 3 4).all (fun t =>
      decide (t.2 = [3,1,1,1] ∨ t.2 = [3,3])) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp test _ hx) with hd|hd
  · obtain ⟨a,_,ha,_⟩ := Cover.orbit g
    exact alone h (ha a rfl) ht hd
  exact paired h ht hd hp hq

end J2.Integral364

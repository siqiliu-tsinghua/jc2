module

public import J2.Poles.TwoContributors
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # Isolating the residue of a heavy orbit on a finite cover -/

@[expose] public section
noncomputable section
namespace J2.Branch
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V : Plane K} {r s g M B u v D c k l N i a : ℕ} {z J : K}

/-- The only possible heavy orbit of a possibly ramified crossing. -/
theorem orbit_bound (h : Branch P Q H z g r s M B u v D c k)
    (h₀ : D < c*(l+1))
    (hc : ((Sieve.Edge.mk M B u v D c k).corners r s).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun j => decide (j ≤ l ∨ j = k)) = true) :
    ∃ x : K, x ≠ 0 ∧
      (∀ t, t^v = x^v → (GD.unitLeading (col H)).rootMultiplicity t = k) ∧
      ∀ t, t^v ≠ x^v → (GD.unitLeading (col H)).rootMultiplicity t ≤ l := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  simp only [Bool.and_eq_true,decide_eq_true_eq,Opposite.masses_total] at hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (z^u) h.edge.pos
  have hn : x ≠ 0 := by
    rintro rfl
    rw [zero_pow h.edge.pos.ne'] at hx
    exact pow_ne_zero u h.root_ne hx.symm
  refine ⟨x,hn,?_,?_⟩
  · intro t ht
    have ht' : t ≠ 0 := by
      rintro rfl
      rw [zero_pow h.edge.pos.ne'] at ht
      exact pow_ne_zero v hn ht.symm
    rw [hh.order ht',ht,hx,hz]
  intro t ht
  by_cases he : t = 0
  · subst t
    have hn := (Cover.positive_zero h).2
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hn.trans_lt h₀))
  rw [hh.order he]
  by_contra! hl
  have hm := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem hh.ne).mpr
    (by omega : 0 < L.rootMultiplicity (t^v)),rfl⟩
  have hu := of_decide_eq_true (List.all_eq_true.mp hp.2 _ hm)
  rw [hx] at ht
  have hd := Cover.two_orders hh.ne ht
  omega

/-- If the residue transforms trivially on that orbit, vanishing of the sum
forces vanishing at a single root. The other roots are bounded by the clock. -/
theorem covered_zero (h : Branch P Q H z g r s M B u v D c k)
    (hf : Face r s D c B U V (GD.unitLeading (col H)) J)
    (hp : Cover.Character u v (r*D) U) (hq : Cover.Character u v (s*D) V)
    (hi : AtIndex U V (r*B) N i 0) (h₀ : D < c*(l+1))
    (hc : ((Sieve.Edge.mk M B u v D c k).corners r s).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun j => decide (j ≤ l ∨ j = k)) = true)
    (hl : c*l ≤ D) (hd : (↑(r*D:ℕ)+i-↑(s*D:ℕ):ℤ)*↑(r*l:ℕ) < ↑(r*D:ℕ))
    (hN : i+2*(r*D) < N) (ha : a*u ≡ 1 [MOD v]) (he : r*D+i ≡ s*D+u [MOD v]) :
    ∃ x : K, (GD.unitLeading (col H)).rootMultiplicity x = k ∧
      Vanishes (center x U) (center x V) (r*k) N i := by
  obtain ⟨x,hx,ho,ht⟩ := h.orbit_bound h₀ hc
  obtain ⟨T,W,hw,he'⟩ := hi
  have hb := hw.border_of_degree (by omega) (hf.monic.pow r) (by rw [natDegree_pow,hf.degree])
    one_ne_zero (by rw [map_one,one_mul,hf.first])
  have hz := (rootMultiplicity_pos hf.monic.ne_zero).mp (Cover.positive_zero h).1
  refine ⟨x,ho x rfl,Cover.orbit_zero hw hb hf.monic hf.degree hz h.degrees.left_pos
    hp hq h.edge.pos ha he h.edge.kp (by omega) hx (ho x rfl) ho ?_ he'⟩
  intro t hk hn _ hv
  exact hf.light_through hk (ht t hn) hl hd hN le_rfl hv

end J2.Branch

module

public import J2.Opposite.Labels

/-! # Coverage of reverse labels by the GD tests -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H F : Plane K} {z c : K} {L : Polynomial K}
  {r s A B g M b p k w u v D C₀ t : ℕ}

theorem Edge.before (h : Edge P Q H r s A B p k w c)
    (hb : Branch P Q F z g r s M b u v D C₀ t)
    (o : Orbits (row H) L p ((row H).rootMultiplicity 0)) :
    (⟨p,k,w,(row H).rootMultiplicity 0,masses L⟩ : Label) ∈ before A B D C₀ := by
  have ht := o.total
  rw [h.degree] at ht
  have hl : 0 < L.natDegree := by
    have := h.gap
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero,add_zero] at ht
    omega
  apply mem_before h.pp h.slope h.primitive h.lower
    (h.upper hb.minimal.keller hb.degrees.left_pos) h.weight _ _ (h.step hb 0) _ _ (masses_sorted L)
  · rwa [masses_total]
  · rwa [masses_total]
  · rw [masses_total]; exact h.orbit_mass hb o
  · intro i hi
    refine ⟨masses_pos o.ne hi,?_⟩
    obtain ⟨a,_,rfl⟩ := (masses_mem _).mp hi
    exact h.representative hb o a

theorem Edge.integer (h : Edge P Q H r s A B p k w c)
    (hk : Keller P Q) (hr : 0 < r)
    (o : Orbits (row H) L p ((row H).rootMultiplicity 0)) :
    (⟨p,k,w,(row H).rootMultiplicity 0,masses L⟩ : Label).integer = true := by
  simp only [Label.integer,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
  rcases h.alternatives hk hr with ⟨a,ha,ho,hd⟩|⟨d,hd,hp⟩
  · rw [o.order ha] at ho hd
    exact .inl ⟨_,(masses_mem L).mpr ⟨a^p,(GD.root_mem o.ne).mpr ho,rfl⟩,hd⟩
  · exact .inr ⟨⟨d,hd⟩,by rwa [hd,Nat.mul_div_cancel_left _ h.wp]⟩

theorem Edge.count (h : Edge P Q H r s A B p k w c)
    (hk : Keller P Q) (hr : 0 < r)
    (o : Orbits (row H) L p ((row H).rootMultiplicity 0)) :
    (⟨p,k,w,(row H).rootMultiplicity 0,masses L⟩ : Label).count = true := by
  obtain ⟨N,D,he,_⟩ := h.clock hk hr
  simp only [Label.count,decide_eq_true_eq,masses_sum]
  exact o.count he

theorem Edge.mem (h : Edge P Q H r s A B p k w c)
    (hb : Branch P Q F z g r s M b u v D C₀ t)
    (o : Orbits (row H) L p ((row H).rootMultiplicity 0)) :
    (⟨p,k,w,(row H).rootMultiplicity 0,masses L⟩ : Label) ∈ labels A B D C₀ :=
  List.mem_filter.mpr ⟨h.before hb o,Bool.and_eq_true_iff.mpr
    ⟨h.integer hb.minimal.keller hb.degrees.left_pos o,
      h.count hb.minimal.keller hb.degrees.left_pos o⟩⟩

end J2.Opposite

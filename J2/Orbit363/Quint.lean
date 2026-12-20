module

public import J2.Orbit363.Exterior
public import J2.Cover.Cyclic

/-! # The double interpolation test leaves only a quintuple orbit -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



structure Quint (f A : K[X]) (z : K) : Prop where
  orbit : Orbits f A 4 1
  monic : A.Monic
  degree : A.natDegree = 8
  nz : z ≠ 0
  heavy : A.rootMultiplicity (z^4) = 5
  other : ∀ t : K, t ≠ z^4 → A.rootMultiplicity t ≤ 2

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem Quint.order (h : Quint f A z) (he : t^4 = z^4) : f.rootMultiplicity t = 5 := by
  have hn : t ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 4 h.nz (he.symm.trans (by simp))
  rw [h.orbit.order hn,he,h.heavy]

theorem doubles (h : Sheet P Q R f J) (hs : Tests P Q b α β)
    (h₁ : ∀ t : K, f.rootMultiplicity t ≤ 2) (h₂ : ∃ t : K, f.rootMultiplicity t = 2) :
    False :=
  (DoubleTests.Roots.mk h.fixed h₁ h₂).exclude h.toData.toFace rfl (by decide)
    (by decide) (by decide) (l := 11) (by decide) (by decide +kernel)
    (a := 16) (b := 3) (by decide) (.inl rfl) rfl rfl
    (i := 16) rfl (N := 1024) (by decide) (by decide) (by decide)
    (fun _ hj => hs.double hj)

theorem quint_of_doubles (h : Branch P Q H z d 2 3 88 33 11 4 11 7 k) (hk : k = 2 ∨ k = 5)
    (hfix : (GD.unitLeading (col H)).rootMultiplicity 0 = 1)
    (hdeg : (GD.unitLeading (col H)).natDegree = 33)
    (hn : ¬ DoubleTests.Roots (GD.unitLeading (col H))) :
    ∃ A : K[X], ∃ x : K, Quint (GD.unitLeading (col H)) A x := by
  obtain ⟨A,κ,hp,ht⟩ := h.positions
  have ho := h.column_positions hp
  rw [← ho.order_zero,hfix] at ho
  have hd : A.natDegree = 8 := by
    have he := ho.total
    rw [hdeg] at he
    omega
  have hall : ∀ t : K, A.rootMultiplicity t ≤ 2 ∨ A.rootMultiplicity t = 5 := by
    have hh : ((Sieve.Edge.mk 88 33 11 4 11 7 k).corners 2 3).all
        (fun t => t.2.all (fun i => decide (i ≤ 2 ∨ i = 5))) = true := by
      rcases hk with rfl|rfl <;> decide +kernel
    intro t
    by_cases hn : A.rootMultiplicity t = 0
    · left; omega
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hh _
      (h.corners hp ht)) _ ((Opposite.masses_mem A).mpr
        ⟨_,(GD.root_mem ho.ne).mpr (Nat.pos_of_ne_zero hn),rfl⟩))
  by_cases hh : ∃ w : K, A.rootMultiplicity w = 5
  · obtain ⟨w,hw⟩ := hh
    obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 4)
    have hx : x ≠ 0 := by
      intro he
      rw [he,zero_pow (by decide : 4 ≠ 0),rootMultiplicity_eq_zero ho.nz] at hw
      contradiction
    refine ⟨_,_,ho,hp.monic,hd,hx,hw,?_⟩
    intro t h'
    have := Cover.two_orders ho.ne h'
    have := hall t
    omega
  obtain ⟨x,hx,hx',_⟩ := Cover.orbit h
  have h₂ : k = 2 := hk.resolve_right (fun e => hh ⟨_,ht.trans e⟩)
  refine (hn ⟨hfix,?_,x,(hx' _ rfl).trans h₂⟩).elim
  intro t
  by_cases hn : t = 0
  · rw [hn,hfix]; decide
  rw [ho.order hn]
  exact (hall _).resolve_right (fun e => hh ⟨_,e⟩)

theorem quint (h : Branch P Q H z 121 2 3 88 33 11 4 11 7 k) (hk : k = 2 ∨ k = 5)
    (g : Sheet U V R (GD.unitLeading (col H)) J) (hs : Tests U V b α β) :
    ∃ A : K[X], ∃ x : K, Quint (GD.unitLeading (col H)) A x := by
  exact quint_of_doubles h hk g.fixed g.degree fun r => doubles g hs r.small r.pair

end J2.Orbit363

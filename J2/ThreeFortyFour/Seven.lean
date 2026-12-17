module

public import J2.NineBranches.Seven
public import J2.RatioMoment.Heavy
public import J2.RatioMoment.Table
public import J2.Path.Apply

/-! # Two conjugate septuple centers among eleven simple roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

open scoped Classical in
theorem seven (g : Routed P Q H z 3 4 60 25 60 25 5 2 5 3 7 ⟨60,5,[]⟩) : False := by
  have h := g.toBranch
  let f := GD.unitLeading (col H)
  obtain ⟨U,V,R,J,w,_,_⟩ := Cover.full h (γ := 7) rfl rfl
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  obtain ⟨L,c,hp,hz⟩ := h.positions
  have hs := h.corners hp hz
  rw [show (Sieve.Edge.mk 60 25 5 2 5 3 7).corners 3 4 =
      [(0,[7,1,1,1,1,1])] by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hs
  have ht (t : K) (hn : t^2 ≠ a^2) : f.rootMultiplicity t ≤ 1 := by
    by_cases he : t = 0
    · subst t
      have hh := (Cover.positive_zero h).2
      unfold f; omega
    have hw := h.column_positions hp
    have hh : f.rootMultiplicity t = L.rootMultiplicity (t^2) := hw.order he
    have hu := hl t he hn
    change 2*(f.rootMultiplicity t+7) ≤ 25 at hu
    by_contra! hd
    have hm := (Opposite.masses_mem L).mpr ⟨t^2,(GD.root_mem hw.ne).mpr (by omega),hh.symm⟩
    rw [hs.2] at hm
    simp at hm
    omega
  have hc : (group f 7).card ≤ 2 := by
    refine (Finset.card_le_card (show group f 7 ⊆ {a,-a} from ?_)).trans
      (by simp [(neg_ne_self.mpr ha).symm])
    intro t hh
    have he := (Finset.mem_filter.mp hh).2
    have hs : t^2 = a^2 := by by_contra hn; have := ht t hn; omega
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hs
  have hh : RatioMoment.Heavy 3 4 5 3 25 7 1 1 1 U V f J a := by
    refine ⟨w.toFace,ho a rfl,fun t => ?_,by omega,?_⟩
    · by_cases he : t^2 = a^2
      · exact Or.inr (ho _ he)
      exact Or.inl (ht _ he)
    exact RatioMoment.of_table w.table (by decide) (by decide) w.source (by decide)
      (E' := 510) (F' := 680) rfl rfl (by decide) (by decide) 1
  have hv := hh.quiet (i := 6) (N := 100)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 2 3) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := hh.read hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 2 3) rfl (d := 1) rfl (by decide)
    (w := 1) rfl (by decide)
  exact NineBranches.seven_pole t (by norm_num [w.jn]) hd h₀ (by simpa using hdiv)

end J2.ThreeFortyFour

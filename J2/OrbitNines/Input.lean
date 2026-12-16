module

public import J2.OrbitNines.Scale
public import J2.Cover.Single
public import J2.Cover.Full
public import J2.Opposite.Count

/-! # Three simultaneous terminal charts of slope three halves -/

@[expose] public section
noncomputable section
namespace J2.OrbitNines
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R H U V G D : Plane K}
    {u v a b z w t J : K} {f g A B T : K[X]}
    {m n i j l k r s d E : ℕ}
open scoped Classical

structure Model (P Q R : Plane K) (f : K[X]) (J : K) (p : Fin 3 → K) : Prop extends
    Data 2 3 14 4 35 10 P Q R f J where
  inj : Function.Injective p
  order : ∀ i, f.rootMultiplicity (p i) = 9
  light : ∀ t, (∀ i, t ≠ p i) → f.rootMultiplicity t ≤ 3
  tie : ∀ i, Tie (center (p i) P) (center (p i) Q) 2 3 9 3 2

variable [CharZero K] [IsAlgClosed K]

theorem input (h : Branch P Q H z 112 2 3 77 35 7 3 14 4 9) :
    ∃ P Q R : Plane K, ∃ f J p, Model P Q R f J p := by
  obtain ⟨α,β,R,J,g⟩ := Cover.full_coordinates h (γ := 10) rfl rfl
  have ch₁ := Cover.from_mixed (by decide : 0 < 3) h.leading_left.bound α
  have ch₂ := Cover.from_mixed (by decide : 0 < 3) h.leading_right.bound β
  have hz := pow_ne_zero 7 h.root_ne
  let S := (X^3-C (z^7)).roots.toFinset
  have hs : Fintype.card S = 3 := by rw [Fintype.card_coe]; exact fiber_card (by decide) hz
  let e := (Fintype.equivFinOfCardEq hs).symm
  let p := fun i => (e i).val
  have hp : Function.Injective p := fun _ _ he => e.injective (Subtype.ext he)
  have hm (t : K) : t ∈ S ↔ t^3 = z^7 := by
    simp only [S,Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 3) (z^7)),
      IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  have ht (i : Fin 3) : p i ^ 3 = z^7 := (hm _).mp (e i).property
  obtain ⟨ho,hl⟩ := Cover.other_orbits h (l := 3) (by decide) (by
    rw [show (Sieve.Edge.mk 77 35 7 3 14 4 9).corners 2 3 =
      [(0,[9,1,1]),(0,[9,2])] by decide +kernel]
    simp)
  have hu := ho (p 0) (ht 0)
  obtain ⟨U,V,path,_,tt⟩ := (g.chart hu (by decide)).forced (a := 3) (b := 2)
    (by decide +kernel) (by decide) rfl
  obtain ⟨a,rfl,rfl⟩ := linear path tt (by decide)
  have eq (T : Plane K) : subst (x K) (shiftY 1 a) (center (p 0) T) =
      center (p 0) (subst (x K) (shiftY 1 a) T) := by
    simp [shiftY,center,subst_subst,add_assoc,add_comm,add_left_comm]
  rw [eq,eq] at tt
  refine ⟨_,_,_,_,_,p,g.shear (by decide : 0 < 1) (by decide) a,hp,
    fun i => ho _ (ht i),?_,?_⟩
  · intro t hn
    apply hl
    intro he
    obtain ⟨i,hi⟩ := e.surjective ⟨t,(hm _).mpr he⟩
    exact hn i (congrArg Subtype.val hi).symm
  intro i
  exact at_cube (character ch₁ a) (character ch₂ a) tt
    (by intro he; exact hz (by rw [← ht 0,he]; simp)) ((ht i).trans (ht 0).symm)

end J2.OrbitNines

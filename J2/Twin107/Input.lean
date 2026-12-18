module

public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Opposite.Count

/-! # Two ninefold roots over the width 5/2 column -/

@[expose] public section
noncomputable section
namespace J2.Twin107
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R H : Plane K} {z b v J u : K}
    {f g A B F W : K[X]} {i j m k l : ℕ} {p : Fin 2 → K}

structure Model (P Q R : Plane K) (f : K[X]) (J : K) (p : Fin 2 → K) : Prop extends
    Data 2 3 5 3 35 7 P Q R f J where
  inj : Function.Injective p
  order : ∀ i, f.rootMultiplicity (p i) = 9
  light : ∀ t, (∀ i, t ≠ p i) → f.rootMultiplicity t ≤ 1
  tie : ∀ i, Tie (center (p i) P) (center (p i) Q) 2 3 9 1 2

variable [CharZero K] [IsAlgClosed K]

theorem input (h : Branch P Q H z 120 2 3 85 35 5 2 5 3 9) :
    ∃ P Q R : Plane K, ∃ f J p, Model P Q R f J p := by
  obtain ⟨_,_,R,J,g⟩ := Cover.full_coordinates h (γ := 7) rfl rfl
  have hz := pow_ne_zero 5 h.root_ne
  let S := (X^2-C (z^5)).roots.toFinset
  have hs : Fintype.card S = 2 := by rw [Fintype.card_coe]; exact fiber_card (by decide) hz
  let e := (Fintype.equivFinOfCardEq hs).symm
  let p := fun i => (e i).val
  have hp : Function.Injective p := fun _ _ he => e.injective (Subtype.ext he)
  have hm (t : K) : t ∈ S ↔ t^2 = z^5 := by
    simp only [S,Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 2) (z^5)),
      IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  have ht (i : Fin 2) : p i ^ 2 = z^5 := (hm _).mp (e i).property
  obtain ⟨ho,hl⟩ := h.heavy_orbit (l := 1) (by decide) (by decide +kernel)
  refine ⟨_,_,R,_,J,p,g,hp,fun i => ho _ (ht i),?_,?_⟩
  · intro t hn
    apply hl
    intro he
    obtain ⟨i,hi⟩ := e.surjective ⟨t,(hm _).mpr he⟩
    exact hn i (congrArg Subtype.val hi).symm
  intro i
  have a := g.chart (ho _ (ht i)) (by decide)
  obtain ⟨_,_,path,_,t⟩ := a.forced (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial a (by decide)
  exact t

end J2.Twin107

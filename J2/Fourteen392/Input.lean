module

public import J2.CommonRow.Lower
public import J2.CommonRow.Descendants
public import J2.ThreeNinetyFive.Table
public import J2.Path.Witness

/-! # The common index and ordinary degree bounds at the fourteenfold crossing -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}

structure Column (i : ℕ) (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Exterior 3 4 14 6 14 i 1 P Q f J where
  origin : f.rootMultiplicity 0 = 2
  hp : Level (dir 1 1) P 42
  hq : Level (dir 1 1) Q 56

omit [CharZero K] [IsAlgClosed K] in
theorem Column.parent (h : Column i P Q f J) (t : K) : Parent (center t P) 3 14 2 :=
  parent_of_order (by decide) h.monic.ne_zero h.first (w := 0) (by rw [h.origin]) t

theorem input (g : Routed P Q H z 3 4 84 14 84 14 7 1 14 6 k ⟨84,7,[]⟩)
    (hk : (k = 4 ∨ k = 8) ∧ i = 91 ∨ k = 12 ∧ i = 63) :
    ∃ U V : Plane K, ∃ f J w, Column i U V f J ∧ f.rootMultiplicity w = k ∧
      ∀ t, f.rootMultiplicity t ≤ 2 ∨ f.rootMultiplicity t = 4 ∨
        f.rootMultiplicity t = 8 ∨ f.rootMultiplicity t = 12 := by
  have h := g.toBranch
  obtain ⟨a,b,J,_,_,t⟩ := Cover.face_coordinates h
  obtain ⟨hp,hl⟩ := Cover.positive_zero h
  obtain ⟨w,_,hw,_⟩ := Cover.orbit h
  have hz := hw w rfl
  obtain ⟨j,hj⟩ := CommonRow.index t (z := 0) hp (by omega)
  have hh := hj.mem t (l := [(GD.unitLeading (col H)).rootMultiplicity 0,k])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro _ (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨w,hz⟩) 2
  have ht : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    by_contra hn
    have hu : candidates 2 3 4 14 6 [1,k] = [] := by
      rcases hk with ⟨rfl|rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
    rw [show (GD.unitLeading (col H)).rootMultiplicity 0 = 1 by omega,hu] at hh
    contradiction
  have hc : candidates 2 3 4 14 6 [2,k] = [i] := by
    rcases hk with ⟨rfl|rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  rw [ht,hc,List.mem_singleton] at hh
  subst j
  have he : Exterior 3 4 14 6 14 i 1 _ _ _ J :=
    ⟨t,hj,rfl,by decide,⟨0,hp,by omega⟩,by
      rcases hk with ⟨_,rfl⟩|⟨_,rfl⟩ <;> intro j hs hc hi <;> omega⟩
  have hu := (Cover.level (u := 7) (v := 1) (B := 14) (D := 14) (γ := 8) rfl rfl
    h.degrees.left h.leading_left.bound).C_mul a
  obtain ⟨U,V,u,_,hu,hv⟩ := he.lower (fun _ _ => True) (by intros;trivial) trivial (by decide) hu
  refine ⟨U,V,_,J,w,⟨u,ht,hu,hv⟩,hz,?_⟩
  obtain ⟨L,_,ho,hz⟩ := h.positions
  have hf := h.column_positions ho
  have hb : ((Sieve.Edge.mk 84 14 7 1 14 6 k).corners 3 4).all
      (fun x => x.2.all fun m => decide (m ≤ 2 ∨ m = 4 ∨ m = 8 ∨ m = 12)) = true := by
    rcases hk with ⟨rfl|rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
  intro x
  by_cases hx : x = 0
  · left; rw [hx,ht]
  rw [hf.order hx]
  by_cases ha : L.rootMultiplicity (x^1) ≤ 2
  · exact .inl ha
  have hm := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem hf.ne).mpr
    (show 0 < L.rootMultiplicity (x^1) by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb _ (h.corners ho hz)) _ hm)

end J2.Fourteen392

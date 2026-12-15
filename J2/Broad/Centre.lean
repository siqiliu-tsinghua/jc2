module

public import J2.Broad.Outer
public import J2.UnitSource.Terminal
public import J2.GD.Count

/-! # A nonzero triple centre on the outer face -/

@[expose] public section
noncomputable section
namespace J2.Broad
open Polynomial Residue CommonRow TwoRoots

variable {K : Type*} [Field K] {P Q U V T W H : Plane K}
    {f g p q : K[X]} {z J u L v c : K} {i j k d e n a b m : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

theorem centre (h : First (localJac 12 18 P Q) 23 (C J*X)) (hn : J ≠ 0)
    (hz : z ≠ 0) : UnitSource 12 18 23 (center z P) (center z Q) := by
  obtain ⟨W,hw,hW⟩ := h.eq
  refine ⟨center z W,?_,?_⟩
  · rw [center,localJac_subst_y,hw,map_mul,map_pow,subst_x,
      show MvPolynomial.pderiv 1 (y K+MvPolynomial.C z) = 1 by simp [y],mul_one]
  rw [border_center,hW,eval_comp]
  simpa using mul_ne_zero hn hz

variable [CharZero K] [IsAlgClosed K]

theorem Outer.triple (h : Outer P Q) :
    ∃ z : K, UnitSource 12 18 23 (center z P) (center z Q) ∧
      Starts (center z P) 6 ∧ Starts (center z Q) 9 := by
  classical
  obtain ⟨J,hJ,hj⟩ := h.source
  have hp := h.left.ne
  have hq := h.right.ne
  have h₀ : (border P).rootMultiplicity 0 = 6 := (row_order_zero _).trans h.left.ord
  have hs : (∑ z ∈ (border P).roots.toFinset.erase 0, (border P).rootMultiplicity z) = 6 := by
    have he := Finset.add_sum_erase _ (fun z => (border P).rootMultiplicity z)
      ((GD.root_mem hp).mpr (by omega : 0 < (border P).rootMultiplicity 0))
    rw [GD.degree_sum,h.degree,h₀] at he
    omega
  obtain ⟨z,hz,hnd⟩ : ∃ z ∈ (border P).roots.toFinset.erase 0,
      ¬4 ∣ (border P).rootMultiplicity z := by
    by_contra! ht
    have hh : 4 ∣ 6 := hs ▸ Finset.dvd_sum ht
    omega
  have hm := Finset.single_le_sum (f := fun z => (border P).rootMultiplicity z)
    (fun _ _ => Nat.zero_le _) hz
  rw [hs] at hm
  have hu := centre hj hJ (Finset.mem_erase.mp hz).1
  have hr := (layer_border rfl hp 12).rel (layer_border rfl hq 18) (hj.layer _) (by decide)
  have he := hr.orders (by decide) hp hq (by rw [h.degree]; decide) z
  rcases (show (border P).rootMultiplicity z = 2 ∨ (border P).rootMultiplicity z = 6 by
    omega) with ho|ho
  · exact (UnitSource.simple (D := 6) hu (row_center_starts hp ho)
      (row_center_starts hq (by omega)) (by decide) (by decide) (by decide) (by decide)).elim
  exact ⟨z,hu,row_center_starts hp ho,row_center_starts hq (by omega)⟩

theorem triple {s : Coords K} (h : Eighteen.Wide P Q s J) :
    ∃ (U V : Plane K), ∃ F i f, UnitSource 12 18 23 U V ∧ Starts U 6 ∧ Starts V 9 ∧
      Expansion 2 3 F ∧ First (F 6 U V) i f ∧ 20 ≤ i := by
  obtain ⟨A,B,F,i,f,ha,e,hi,hn⟩ := outer_gap h
  obtain ⟨z,hz,hp,hq⟩ := ha.triple
  exact ⟨_,_,_,_,_,hz,hp,hq,e,e.center hi z,hn⟩

end J2.Broad

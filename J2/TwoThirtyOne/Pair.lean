module

public import J2.TwoThirtyOne.Small

/-! # Two equal and opposite values for the central moments -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyOne
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {J z : K}

structure Pair (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Data 2 7 3 2 9 1 P Q R f J where
  leftRoot : f.rootMultiplicity 0 = 4
  rightRoot : f.rootMultiplicity 1 = 4
  test : Test P Q

theorem Twin.pair (h : Twin P Q R f J) : ∃ U V W, Pair U V W f J := by
  have hz := h.leftRoot
  obtain ⟨_,_,_,g⟩ := h.diagonal_data (by decide) (by decide) (by decide) (by decide)
    (z := 0) (by omega) (by omega)
  obtain ⟨_,_,_,u,hs⟩ := g.triple_side (by decide) rfl (z := 0) (by omega) (by omega)
  exact ⟨_,_,_,u,hz,h.rightRoot,hs.elim (small u hz) (split u hz)⟩

structure Quartics (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Face 2 7 3 2 9 P Q f J where
  leftRoot : f.rootMultiplicity 0 = 4
  rightRoot : f.rootMultiplicity 1 = 4

omit [CharZero K] [IsAlgClosed K] in
theorem Pair.quartics (h : Pair P Q R f J) : Quartics P Q f J :=
  ⟨h.toFace,h.leftRoot,h.rightRoot⟩

theorem Quartics.opposite {S : Plane K} {N : ℕ} {a d : K} (h : Quartics P Q f J)
    (hs : Piece (P^3) (weight a d*Q) R S 54 N) (hb : border R = border (P^3))
    (hN : 100 ≤ N) (he : entry S 5 53 = 0) :
    ∃ v : K, Value (center 0 (P^3)) (center 0 (weight a d*Q)) 24 N 5 v ∧
      Value (center 1 (P^3)) (center 1 (weight a d*Q)) 24 N 5 (-v) := by
  have hf : border R = f^6 := by rw [hb,map_pow,h.first,← pow_mul]
  obtain ⟨g,U,V,w,hm,hd,hg,h₁,hw,hU,hv,h₂⟩ :=
    hs.at_root (r := 6) (m := 9) hf h.monic h.degree h.rightRoot
      (by decide) (by decide) (by decide) (by omega : 5 < N)
  have hr := h.leftRoot
  rw [h₁,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hm.ne_zero),
    rootMultiplicity_eq_zero (p := (X-C 1)^4) (by simp [IsRoot]),zero_add] at hr
  have ho : (border U).rootMultiplicity 0 = 24 := by rw [hU,order_pow hm.ne_zero,hr]
  have hj := (h.source.multiple (weight a d)).denominator (by decide : 0 < 3)
  have h₀ := hw.select_rational ho (by decide) (by decide) (i := 5) (by norm_num; omega) hj (by
    intro t ht _
    have hl := other_order hm.ne_zero hr ht
    rw [hU,order_pow hm.ne_zero]
    norm_num
    omega)
  change entry S 5 53 = w + entry V 5 29 at h₂
  have hn : w = -entry V 5 29 := eq_neg_of_add_eq_zero_left (h₂.symm.trans he)
  rw [hn] at hv
  exact ⟨_,h₀,hv⟩

theorem Pair.opposite (h : Pair P Q R f J) :
    ∃ (a d v : K), Value (center 0 (P^3)) (center 0 (weight a d*Q)) 24 100 5 v ∧
      Value (center 1 (P^3)) (center 1 (weight a d*Q)) 24 100 5 (-v) := by
  obtain ⟨a,d,ht⟩ := h.test
  obtain ⟨S,hs⟩ := h.table.power_table (by decide : 0 < 3) (by decide)
    (by decide) (weight_level a d)
  have he := ht S hs
  exact ⟨a,d,h.quartics.opposite (hs.forward 100) rfl le_rfl he⟩

end J2.TwoThirtyOne

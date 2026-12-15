module

public import J2.DoubleSeven.Profile

/-! # The ordinary residue dichotomy and the first transverse moment -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ} {ε : K}
open TwoTwentyEight

theorem Clearing.units_of (c : Clearing P Q Z) (h : PairFace P Q f J) (e : EndPoint z ε) :
    entry (center z Z) 4 6 ≠ 0 ∧ entry (center z Z) 5 4 ≠ 0 := by
  obtain ⟨M,hm⟩ := h.factor
  have t := c.site_of h hm e
  have a := t.record
  have r := t.frame a
  exact ⟨fun he => r.fourth (by rw [a.z.read 4 6 rfl,entry_scale,he,mul_zero,mul_zero]),
    fun he => r.fifth (by rw [a.z.read 5 4 rfl,entry_scale,he,mul_zero,mul_zero])⟩

theorem Clearing.units (c : Clearing P Q Z) (h : Twin P Q R f J) (e : EndPoint z ε) :
    entry (center z Z) 4 6 ≠ 0 ∧ entry (center z Z) 5 4 ≠ 0 :=
  c.units_of h.pairFace e

theorem Twin.capped (h : Twin P Q R f J) (cap : Bound (axis 0) P 8)
    (c : Clearing P Q Z) (a : Profile Z i l p) (hi : 5 ≤ i) (hu : i < 8) :
    (span K^l*p).natDegree ≤ 9 := by
  have hr := h.leftRoot
  have ho := (h.outer_orders (z := 0) (by decide) (by decide) (by decide)
    (by omega) (by omega)).2
  suffices (span K^l*p).natDegree + 4 ≤ 13 by omega
  apply a.bound (by decide)
  intro j hj hd
  obtain ⟨S,hs⟩ := table h.table.monic (by decide) (by decide : 0 < 5) h.table.first
    (n := j+60) (Q := y K^j*Q) (by
      rw [Nat.cast_add,add_mul]
      exact ((bound_y K _).pow j).mul h.table.second)
  rw [a.moment hs (by decide) (by rw [natDegree_pow,span_degree]) den_monic h.quiet c.relation hu hd]
  exact ho.capped_moment cap (t := 5) rfl h.table h.source
    (by decide) (G := 192) rfl (H := 288) rfl (by decide) (by decide) (by decide)
    hs (by omega) (by omega)

theorem Clearing.first (c : Clearing P Q Z) (h : Twin P Q R f J) (cap : Bound (axis 0) P 8) :
    ∃ N, Profile Z 5 4 N ∧ N.natDegree ≤ 1 ∧ N.eval 0 ≠ 0 ∧ N.eval 1 ≠ 0 := by
  obtain ⟨N,a,_⟩ := c.profile h (i := 5) (l := 4) (by decide) (by decide) (by decide)
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  refine ⟨N,a,?_,fun he => (c.units h e₀).2
    (by rw [Profile.value a (by decide) e₀,he,mul_zero]),
    fun he => (c.units h e₁).2 (by rw [Profile.value a (by decide) e₁,he,mul_zero])⟩
  have hd := h.capped cap c a (by decide) (by decide)
  rcases Profile.degree_le (j := 0) (d := 1) (l := 4) (p := N) (by omega) with hn|rfl
  · omega
  simp

theorem Twin.cases (h : Twin P Q R f J) :
    (∃ U V W, Twin U V W f J ∧ Bound (axis 0) U 8 ∧ Bound (axis 0) V 12) ∨
      ∃ Z, Clearing P Q Z ∧ entry (center 1 Z) 4 6 = entry (center 0 Z) 4 6 := by
  by_cases he : entry R 4 39 = 0
  · obtain ⟨Z,c⟩ := h.clear
    exact Or.inr ⟨Z,c,sub_eq_zero.mp ((c.pole h).symm.trans he)⟩
  have h₀ := h.leftRoot
  obtain ⟨U,V,W,d,hp,hq⟩ := h.bounds_of_residue (z := 0) (by decide) (by decide)
    (by decide) (p := 4) (by decide) rfl (by omega) (by omega) he
  exact Or.inl ⟨U,V,W,⟨d,h.leftRoot,h.rightRoot,h.simple⟩,hp,hq⟩

end J2.DoubleSeven

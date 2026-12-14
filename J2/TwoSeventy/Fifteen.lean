module

public import J2.RationalMoment.Moments
public import J2.DoubleFour.End
public import J2.TwoFiftyFive.FifteenEnd
public import J2.Path.Apply

/-! # Both direct fifteen-degree columns over the horizontal masses seventy and five -/

@[expose] public section
noncomputable section
namespace J2.TwoSeventy
open Polynomial Residue Poles Opposite

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {k : ℕ}

theorem fifteen (g : Routed P Q H z 2 3 75 15 70 15 5 1 5 4 k ⟨70,5,[]⟩)
    (hk : k = 2 ∨ k = 3) : False := by
  obtain ⟨L,κ,hp,hz,hc⟩ := g.forward
  have hm : ∀ q ∈ (Sieve.Edge.mk 70 15 5 1 5 4 k).corners 2 3,
      q.2.sum = 14 ∧ ∀ i ∈ q.2, i ≤ 3 := by
    rcases hk with rfl|rfl <;> decide +kernel
  obtain ⟨hs,ht⟩ := hm _ hc
  have hd : L.natDegree = 14 := (masses_total L).symm.trans hs
  have ho := g.toBranch.column_positions hp
  rw [hd] at ho
  let F := GD.unitLeading (col H)
  have h₀ : F.rootMultiplicity 0 = 1 := ho.order_zero
  have hl (t : K) : F.rootMultiplicity t ≤ 3 := by
    by_cases ha : t = 0
    · rw [ha,h₀]; decide
    unfold F
    rw [ho.order ha,pow_one]
    by_cases hn : L.rootMultiplicity t = 0
    · omega
    exact ht _ ((masses_mem L).mpr ⟨t,(GD.root_mem ho.ne).mpr (by omega),rfl⟩)
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  let U := MvPolynomial.C a*reindex (mixed 5 1) 10 1 P
  let V := MvPolynomial.C b*reindex (mixed 5 1) 15 1 Q
  change Face 2 3 5 4 15 U V F J at hf
  have hu : Bound (mixed 5 1) P (↑(10:ℕ)) := g.leading_left.bound
  have hv : Bound (mixed 5 1) Q (↑(15:ℕ)) := g.leading_right.bound
  have undo {A : Plane K} {e : ℕ} (hh : Bound (mixed 5 1) A e) (u : K) :
      scaleY (X^5) (MvPolynomial.C u*reindex (mixed 5 1) e 1 A) =
        x K^e*(MvPolynomial.C u*A) := by
    erw [map_mul,Bound.undo_column (u := 5) hh,show scaleY (X^5) (MvPolynomial.C u) =
      MvPolynomial.C u from subst_C _ _ _]
    ring
  have h₁ : (slice U 30).eval 0 = 1 := by
    rw [slice_border,hf.first,← (show (F^2).natDegree = 30 by rw [natDegree_pow,hf.degree]),
      coeff_natDegree,(hf.monic.pow 2).leadingCoeff]
  obtain ⟨t,h₂⟩ := light_point g.toBranch hT ha hb (undo hu a) (undo hv b) h₁
  have h : OuterFifteen U V F J :=
    ⟨hf,h₀,(reindex_y _ (hT.minimal.horizontal hT.left).bound).C_mul a,h₂.degree⟩
  have h₃ : CornerBound (dir 1 (↑(6:ℕ))) U 10 30 := by
    have hh := hu.column.C_mul a
    rw [g.degrees.left] at hh
    apply hh.mono
    norm_num [wt_idx]
  have hw := h.three h₂ h₃ (by decide) hl
  by_cases h₄ : (group F 3).Nonempty
  · exact (TwoFiftyFive.TripleColumn.mk hf.monic hf.degree h₀ hl hf.clock hw
      (hw.count (by decide) h₄)).impossible
  have h₅ (w : K) : F.rootMultiplicity w ≤ 2 := by
    have := hl w
    by_contra! hn
    exact h₄ ⟨w,(mem_group (by decide : 0 < 3)).mpr (by omega)⟩
  obtain ⟨S,hS⟩ := hf.clock
  refine (h.two h₂ h₃ (by decide) h₅).no_four hf.monic hf.degree hS h₀ h₅ ⟨z^5,?_⟩
  apply (mem_group (by decide : 0 < 2)).mpr
  have := h₅ (z^5)
  unfold F at *
  rw [ho.order (pow_ne_zero _ g.root_ne),pow_one,hz] at this ⊢
  omega

theorem ninth (g : Routed P Q H z 2 3 75 15 70 15 5 1 5 4 2 ⟨70,5,[]⟩) : False :=
  fifteen g (.inl rfl)

theorem tenth (g : Routed P Q H z 2 3 75 15 70 15 5 1 5 4 3 ⟨70,5,[]⟩) : False :=
  fifteen g (.inr rfl)

end J2.TwoSeventy

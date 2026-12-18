module

public import J2.Eight378.Marked
public import J2.ThreeTwentyNine.Side
public import J2.TwinNine.End

/-! # Isolating the ninth-order side at the unique heavy centre -/

@[expose] public section
noncomputable section
namespace J2.Eight378
open Polynomial Poles Residue
open scoped Classical

open Sieve
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T L G R : Plane K} {z v : K} {i : ℕ}

def single (A b M : ℕ) (t : Track) : Bool :=
  decide (t.candidate.g = A+b → t.candidate.shape.r = 2 → t.candidate.shape.s = 3 →
    t.height = b → M ∈ t.horizontal → A < t.route.endpoint+M)

theorem center {A b M : ℕ} (h : Horizontal P Q T 2 3 A b) (ho : (row T).rootMultiplicity 0 = M)
    (hh : 3*(A+b) = 378) (hp : 0 < M)
    (ht : (afterNine 378 379).all (single A b M) = true) :
    ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ b := by
  have ha : M ∈ Opposite.masses (row T) := (Opposite.masses_mem _).mpr
    ⟨0,(GD.root_mem h.ne).mpr (ho.symm ▸ hp),ho⟩
  intro t ht₀
  by_contra! hu
  obtain ⟨L,a,N,B,u,v,D,c,k,path,hg,he,hl⟩ := h.routed hu (lo := 378) (hi := 379) hh.ge (by omega)
  have hx : track 2 3 A b N B u v D c k path (Opposite.masses (row T)) ∈ afterNine 378 379 := by
    refine List.mem_filter.mpr ⟨hg.remaining_mem hl,?_⟩
    simp only [Track.nine,track,Nat.add_sub_cancel,Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (nine_excludes hg.centered.toNormal)
  have h₀ := List.all_eq_true.mp ht _ hx
  unfold single at h₀
  have h₁ : A < path.endpoint + M := of_decide_eq_true h₀ rfl rfl rfl rfl ha
  have h₂ := Cover.two_orders h.ne ht₀
  rw [h.degree,ho,← he] at h₂
  omega

theorem track6 (g : Routed P Q H z 2 3 108 18 24 9 3 1 3 2 8
    ⟨78,6,[(⟨78,18,6,1,6⟩,[9])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨L',h'⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨a,b,J,ha,hb,h,ht⟩ := s.single_series h' (center h' (h'.order_zero g.centered)
    (by decide) (by decide) (by rw [to379]; decide +kernel))
    (by decide) (N := 180) (by decide) (e := 36) rfl (w := 5) (by decide) (.inl (by decide))
  have h₀ : (GD.unitLeading (col T)).rootMultiplicity 0 = 9 := ho.order_zero
  obtain ⟨w,hw,h₉⟩ := Cluster.realize s.col_ne ho
    (show 9 ∈ Opposite.masses L by simp [hl])
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have hp : Bound (mixed 6 1) P ↑(2*30:ℕ) := s.first.bound
  have hq : Bound (mixed 6 1) Q ↑(3*30:ℕ) := s.second.bound
  have he : i*3 = 30*13 := hi.crossing (a := 3) (v := 6) (α := a) (β := b) g.toBranch
    hp hq ha hb h₀ rfl rfl (by decide) (by decide)
  have hh' : i = 130 := by omega
  subst i
  exact TwinNine.noncancel h hw h₀ ((GD.unit_order s.col_ne w).trans h₉) hi
    (ht 33 (by decide) (by decide))

end J2.Eight378

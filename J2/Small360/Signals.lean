module

public import J2.Small360.Parents

/-! # Reading one weighted coefficient simultaneously at all parents -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q R U V H W T : Plane K} {z J t u w : K} {f L g : K[X]}
    {D c B v a b k m n i j : ℕ}
variable {A l r : ℕ} {path : Sieve.Route}
variable [CharZero K] [IsAlgClosed K]
variable {G : Plane K}

/-- All earlier terms vanish; the displayed one scales by the value of the multiplier. -/
structure Note (P Q : Plane K) (z : K) (i : ℕ) (w : K) : Prop where
  early : ∀ {G : Plane K} {j : ℕ} {t : K}, j < i →
    Value (center z P) (center z (G*Q)) 10 512 j t → t = 0
  read : ∀ {G : Plane K} {t : K},
    Value (center z P) (center z (G*Q)) 10 512 i t → t = (border G).eval z*w

namespace ClusterAt
variable (s : ClusterAt P Q D c a v z U V H) (h : Frame P Q R f J D c B a v)
include s h

omit [CharZero K] [IsAlgClosed K] in
theorem read (hv : Value (center z P) (center z (G*Q)) 10 512 i t)
    (hi : i = 6*a+j) :
    ∃ W, border W = C ((border G).eval z) ∧
      AtIndex (focus a 1 10 U) (W*focus a 1 15 V) 10 128 j t := by
  obtain ⟨α,T,hT⟩ := s.path.carry
  have he := h.setup
  unfold Setup at he
  exact ⟨_,Minors.test_border s.tie.ap s.tie.bp z α (zoom a 1 T) G,
    hT.descend hv (by decide) s.tie.ap s.tie.bp s.tie.first s.tie.second
      (d := 0) (by rw [pow_zero,one_mul]) (by omega) (by omega)⟩

theorem early (hz : z ∈ f.roots.toFinset)
    (hi : i < 6*a+6*v ∨ i < 6*a+7*v ∧ ∀ t : K, (sectionPoly H).rootMultiplicity t ≤ 2)
    (hv : Value (center z P) (center z (G*Q)) 10 512 i t) : t = 0 := by
  rcases lt_or_ge i (6*a) with ha|ha
  · obtain ⟨α,T,hT⟩ := s.path.carry
    have he := h.setup
    unfold Setup at he
    exact hT.early hv (by decide) s.tie.ap s.tie.bp s.tie.first s.tie.second
      (d := 0) (by simp) (by omega) (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨W,_,hw⟩ := s.read h hv hj
  exact (s.child h.setup h.data.toFace (h.order hz)).early (by
    rcases hi with hl|⟨hl,ht⟩
    · exact .inl (by omega)
    exact .inr ⟨by omega,ht⟩) hw

theorem triples (hz : z ∈ f.roots.toFinset) :
    ∃ w : K, Note P Q z (6*a+6*v) w ∧
      (w = 0 → ∀ t : K, (sectionPoly H).rootMultiplicity t ≤ 2) ∧
      (w ≠ 0 → ∃ t : K, (sectionPoly H).rootMultiplicity t = 3) ∧
      ∀ t : K, (sectionPoly H).rootMultiplicity t = 3 →
        196*w^7*(amplitude f 5 z*amplitude (sectionPoly H) 3 t)^3 = 3*(2*J/(v:K))^2 := by
  have g := s.child h.setup h.data.toFace (h.order hz)
  by_cases he : ∃ t : K, (sectionPoly H).rootMultiplicity t = 3
  · obtain ⟨t,ht⟩ := he
    obtain ⟨w,hw,hc,hs⟩ := g.signal ht
    refine ⟨w,⟨fun hi => s.early h hz (.inl hi),?_⟩,fun h' => (hw h').elim,fun _ => ⟨t,ht⟩,?_⟩
    · intro G q hv
      obtain ⟨W,hW,hy⟩ := s.read h hv rfl
      simpa only [hW,eval_C] using hs hy
    intro y hy
    by_cases hh : y = t
    · rwa [hh]
    have := g.other ht hh
    omega
  have hd : ∀ t : K, (sectionPoly H).rootMultiplicity t ≤ 2 := by
    intro t
    have := g.top t
    have hn : (sectionPoly H).rootMultiplicity t ≠ 3 := fun ht => he ⟨_,ht⟩
    omega
  refine ⟨0,⟨fun hi => s.early h hz (.inl hi),?_⟩,fun _ => hd,fun hh => (hh rfl).elim,
    fun _ ht => (he ⟨_,ht⟩).elim⟩
  intro G t hv
  rw [mul_zero]
  exact s.early h hz (.inr ⟨by have := h.setup.index; omega,hd⟩) hv

theorem doubles (hz : z ∈ f.roots.toFinset)
    (hd : ∀ t : K, (sectionPoly H).rootMultiplicity t ≤ 2) :
    ∃ w : K, Note P Q z (6*a+7*v) w ∧ (z = 0 → w ≠ 0) := by
  have g := s.child h.setup h.data.toFace (h.order hz)
  obtain ⟨q,hq,hv⟩ := g.doubles hd
  refine ⟨q,⟨fun hi => s.early h hz (.inr ⟨hi,hd⟩),?_⟩,
    fun he => hq (s.zero he) (s.clock h.setup)⟩
  intro G t hw
  obtain ⟨_,hh,ht⟩ := s.read h hw rfl
  exact hv hh ht

end ClusterAt

end J2.Small360

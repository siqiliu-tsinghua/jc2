module

public import J2.Small360.Narrow
public import J2.Small360.Pure

/-! # Two independent slots per parent -/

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
variable {G : Plane K} {p : K[X]}

theorem Child.selected (h : Child P Q f u J v) (hz : f.rootMultiplicity z = 3)
    (hl : ∀ y : K, y ≠ z → f.rootMultiplicity y ≤ 1)
    (hi : i ≤ 9*v) (hw : AtIndex P (G*Q) 10 128 i t) :
    Value (center z P) (center z (G*Q)) 6 128 i t := by
  have hv := h.index
  obtain ⟨q,hq,h₀⟩ := h.decompose (by omega) hw
  have hp := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity z by omega)
  rw [← hq,Finset.sum_eq_single_of_mem z (by simpa using mem_roots h.monic.ne_zero |>.mpr hp)]
  · have hg := h₀ z hp
    rw [hz] at hg
    exact hg
  intro y hy hn
  have h₁ := (GD.root_mem h.monic.ne_zero).mp hy
  have h₂ := h₀ y ((rootMultiplicity_pos h.monic.ne_zero).mp h₁)
  rw [show f.rootMultiplicity y = 1 by have := hl _ hn; omega] at h₂
  exact h.light (by omega) h₂

def cost (a v j : ℕ) := 12*a+12*v+(2*a+3*v)*j

def Block (P Q : Plane K) (z : K) (p : K[X]) (a v : ℕ) : Prop :=
  ∀ {G : Plane K} {j i : ℕ} {w : K}, j ≤ 4 → i ≤ 8*a+9*v →
    Depth z p j G → Value (center z P) (center z (G*Q)) 10 512 i w →
    2*i ≤ cost a v j → (w ≠ 0 ↔ 2*i = cost a v j ∧ j ≠ 1)

theorem ClusterAt.block (s : ClusterAt P Q D c a v z U V H)
    (h : Frame P Q R f J D c B a v) (hz : z ∈ f.roots.toFinset)
    (ht : (sectionPoly H).rootMultiplicity t = 3)
    (hl : ∀ y : K, y ≠ t → (sectionPoly H).rootMultiplicity y ≤ 1) :
    ∃ p : K[X], p.eval 0 = z ∧ Block P Q z p a v := by
  have g := s.child h.setup h.data.toFace (h.order hz)
  obtain ⟨q,_,h₀⟩ := g.narrow ht
  obtain ⟨α,F,hF⟩ := s.path.drift
  obtain ⟨p,hp,he⟩ := extend h.setup.ap z α F q
  refine ⟨p,hp,?_⟩
  intro G j i w hj hi hd hw hc
  obtain ⟨W,hW,x,hx,hb⟩ := hd.travel s.tie.ap s.tie.bp he
  have e := h.setup
  have ha : a ≤ 7 := by unfold Setup at e; omega
  have hm : a*j ≤ 28 := (Nat.mul_le_mul ha hj).trans (by decide)
  unfold cost at *
  rcases lt_or_ge i (6*a+a*j) with hk|hk
  · have hn := hF.early hw (by decide) s.tie.ap s.tie.bp s.tie.first s.tie.second
      (d := a*j) ⟨_,hW⟩ (by omega) (by omega)
    rw [hn]
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp <;> omega
  obtain ⟨l,hk⟩ := Nat.exists_eq_add_of_le hk
  have hy : AtIndex (focus a 1 10 U) (line q^j*W*focus a 1 15 V) 10 128 l w :=
    hF.descend hw (by decide) s.tie.ap s.tie.bp s.tie.first s.tie.second hW
      (by omega) (by omega)
  have h₁ : l ≤ 9*v ∧ 2*l ≤ 12*v+3*v*j ∧
      (2*i = 12*a+12*v+(2*a+3*v)*j ↔ 2*l = 12*v+3*v*j) := by
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> omega
  have h₂ := g.selected ht hl h₁.1 hy
  have h₃ := h₀ hj (G := line q^j*W) ⟨W,rfl,by rw [hb,eval_C];exact hx⟩ h₂
  rw [h₁.2.2]
  rcases h₁.2.1.eq_or_lt with he|he
  · rw [h₃.2 he (by have := h.setup.index; rcases this with rfl|rfl|rfl <;> omega),and_iff_right he]
  simp [h₃.1 he,he.ne]

variable {U' V' H' : K → Plane K}
namespace Frame
variable (h : Frame P Q R f J D c B a v)
    (s : ∀ z ∈ f.roots.toFinset, ClusterAt P Q D c a v z (U' z) (V' z) (H' z))
include h s
theorem blocks : ∃ p : K → K[X], ∀ z ∈ f.roots.toFinset,
    (p z).eval 0 = z ∧ Block P Q z (p z) a v := by
  have hc (z : K) (hz : z ∈ f.roots.toFinset) :
      ∃ p : K[X], p.eval 0 = z ∧ Block P Q z p a v := by
    obtain ⟨t,ht,hl⟩ := h.pure s z hz
    exact (s z hz).block h hz ht hl
  choose! p hp h' using hc
  exact ⟨p,fun z hz => ⟨hp z hz,h' z hz⟩⟩

end Frame

end J2.Small360

module

public import J2.Poles.ThreeHalves

/-! # Reducing double and triple heights to the first two outer charts -/

@[expose] public section
noncomputable section
namespace J2.Poles.Data
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f : Polynomial K} {J z : K} {r s D B γ : ℕ}

theorem diagonal_data (h : Data r s D 2 B γ P Q R f J) (hg : 0 < γ)
    (hd : D.Coprime 2) (hl : D < B) (hv : D ∣ B)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B) :
    ∃ U V W, Data r s D 2 B 1 U V W f J := by
  obtain ⟨U,V,W,g,hp⟩ := h.lower_two hd hl hv hz hu hg le_rfl h.table.first
  have hq := g.guide_level hd hl hz hu (by decide) (by simp; exact_mod_cast hl) hp
  obtain ⟨T,ht⟩ := Residue.table g.table.monic (Nat.mul_pos (by have := g.left; omega) (by omega))
    (by decide : 0 < 1) hp hq
  exact ⟨U,V,T,g.left,g.right,g.coprime,g.dp,g.bound,g.monic,g.degree,g.clock,
    g.first,g.second,g.jn,g.equation,ht⟩

def DoubleSide (P : Plane K) (m E : ℕ) (a : K) : Prop :=
  (a = 0 ∧ Level (dir 2 1) P m) ∨
    (a ≠ 0 ∧ (faceCol (dir 1 1) m P).rootMultiplicity 0 = E ∧
      (faceCol (dir 1 1) m P).rootMultiplicity a = E)

def TripleSide (P : Plane K) (m E : ℕ) : Prop :=
  Level (dir 3 2) P m ∨ (faceCol (dir 1 1) m P).rootMultiplicity 0 = 2*E

theorem double_side {c : ℕ} (h : Data r s D c B 1 P Q R f J) (hc : 0 < c) (hd : D.Coprime c) (hb : B = 2*D)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B) :
    ∃ U V W a, Data r s D c B 1 U V W f J ∧ DoubleSide U (r*B) (r*D) a := by
  have hl : D < B := by have := h.dp; omega
  have hm : r*B = 2*(r*D) := by rw [hb]; ring
  have ho := (h.outer_orders hc hd hl hz hu).2
  have hp : Level (dir 1 1) P (r*B) := h.table.first
  obtain ⟨a,ha⟩ := ho.choose_root hm hp
  have g := h.shear (l := 1) (by decide) le_rfl a
  have hs := (g.outer_orders hc hd hl hz hu).2
  rcases ha with ha|ha
  · have ht := top_of_mem hp ho.vertex (by simp [wt_idx])
    have hc : PureRow (dir 1 1) P (r*B) a := full_multiplicity (ht.faceCol_ne (by decide))
      (hp.faceCol_degree ho.vertex (by decide) (by decide)) (by simpa using ha)
    obtain ⟨hp',hf⟩ := hc.translate hp (n := 1) (by decide) (by decide)
    exact ⟨_,_,_,0,g,.inl ⟨rfl,hs.half hm hp' hf⟩⟩
  have h₀ : (faceCol (dir 1 1) (↑(r*B:ℕ)) (subst (x K) (shiftY 1 a) P)).rootMultiplicity 0 =
      r*D := by
    have := ho.ep
    rw [OuterOrders.diagonal_shift hp a (by rw [zero_add,ha]; omega),zero_add,ha]
  obtain ⟨b,hb,hb'⟩ := hs.other_root hm g.table.first h₀
  exact ⟨_,_,_,b,g,.inr ⟨hb,h₀,hb'⟩⟩

theorem triple_side (h : Data r s D 2 B 1 P Q R f J) (hd : D.Coprime 2) (hb : B = 3*D)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B) :
    ∃ U V W, Data r s D 2 B 1 U V W f J ∧ TripleSide U (r*B) (r*D) := by
  have hl : D < B := by have := h.dp; omega
  have hm : r*B = 3*(r*D) := by rw [hb]; ring
  have ho := (h.outer_orders (by decide) hd hl hz hu).2
  have hp : Level (dir 1 1) P (r*B) := h.table.first
  rcases ho.triple_root hm hp h.equation h.jn (by rw [Nat.sub_add_cancel h.bound,add_mul]) with
    ⟨a,ha⟩|⟨a,ha⟩
  · have g := h.shear (l := 1) (by decide) le_rfl a
    have hs := (g.outer_orders (by decide) hd hl hz hu).2
    obtain ⟨hp',hf⟩ := ha.translate hp (n := 1) (by decide) (by decide)
    exact ⟨_,_,_,g,.inl (hs.three_halves hm hp' hf)⟩
  have g := h.shear (l := 1) (by decide) le_rfl a
  refine ⟨_,_,_,g,.inr ?_⟩
  have := ho.ep
  rw [OuterOrders.diagonal_shift hp a (by rw [zero_add,ha]; omega),zero_add,ha]

end J2.Poles.Data

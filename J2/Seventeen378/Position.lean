module

public import J2.Seventeen.Outside.Thirds

/-! # Possible outer faces of the height thirty-three column -/

@[expose] public section
noncomputable section
namespace J2.Seventeen378
open Polynomial
open scoped Classical

open Residue Seventeen

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {z J : K}
  {a b k : ℕ} {M : ℕ → ℕ → K}

def Angles (a b : ℕ) : Prop :=
  (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨
  (a = 4 ∧ b = 7) ∨ (a = 2 ∧ b = 5) ∨ 3*a ≤ b

set_option maxHeartbeats 1200000 in
theorem angles (h : Possible 33 a b) : Angles a b := by
  obtain ⟨k,ha,hb,hc,hl,hu,hk,hlk,hs,hd⟩ := h
  have hw : b ≤ 11 := by have := Nat.le_mul_of_pos_right b hk; omega
  have ht : ∀ a : Fin 22, ∀ b : Fin 12, ∀ k : Fin 11, 0 < a.val → 0 < b.val →
      a.val.Coprime b.val → 12*b.val < 66*a.val → a.val < 2*b.val → 0 < k.val →
      (b.val+k.val ≤ 11 ∨ b.val*k.val ≤ 11) →
      66*a.val-12*b.val ∣ (2*b.val-a.val)*(6*k.val) → Angles a.val b.val := by
    unfold Angles
    decide +kernel
  exact ht ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ ha hb hc hl hu hk (by dsimp; omega) hd

theorem upper (a b : ℕ) (h : Possible 33 a b) : a ≤ b := by
  have := angles h
  unfold Angles at this
  omega

def Position (P : Plane K) : Prop :=
  Level (dir 12 3) P 66 ∨
  (Frame 33 P 1 1 ∧ (edge 33 P 1 1).rootMultiplicity 0 = 54) ∨
  (Frame 33 P 1 2 ∧ (edge 33 P 1 2).rootMultiplicity 0 = 42) ∨
  (Frame 33 P 2 3 ∧ (edge 33 P 2 3).rootMultiplicity 0 < 66) ∨
  (Frame 33 P 3 4 ∧ (edge 33 P 3 4).rootMultiplicity 0 < 66) ∨
  (Frame 33 P 4 7 ∧ (edge 33 P 4 7).rootMultiplicity 0 < 66) ∨
  Frame 33 P 2 5 ∨
  (∃ a b, Frame 33 P a b ∧ 3*a ≤ b ∧ 12*b < 66*a)

variable [CharZero K] [IsAlgClosed K] (h : Column 33 4 P Q R H J)
include h

theorem half (r : Frame 33 P 1 2) (ho : (edge 33 P 1 2).rootMultiplicity 0 < 66) :
    (edge 33 P 1 2).rootMultiplicity 0 = 42 := by
  have hn (x : K) : (edge 33 P 1 2).rootMultiplicity x ≠ 66 := by
    by_cases hx : x = 0
    · subst x; exact ho.ne
    have := r.orbit hx
    omega
  obtain ⟨_,x,hx,hd⟩ := h.possible r (by decide) hn
  have := hn x
  have := (order_le_degree _ x).trans_eq r.degree
  have := r.step x
  by_cases hz : x = 0
  · subst x; omega
  have := r.orbit hz
  omega

theorem position : ∃ U V W, Column 33 4 U V W H J ∧ Position U := by
  obtain ⟨P,Q,R,h,hp⟩ := h.lower_of upper (by decide : 1 ≤ 4) le_rfl h.table.first
  have r := h.frame (by decide : 0 < 1) (by decide : 0 < 1) (by decide) (by decide) hp
  by_cases hs : ∃ z, (edge 33 P 1 1).rootMultiplicity z = 66
  · obtain ⟨z,hz⟩ := hs
    have hh : PureRow (dir 1 1) P 66 z := full_multiplicity r.ne r.degree hz
    obtain ⟨hl,hmono⟩ := hh.translate hp (by decide) (n := 1) rfl
    have g := h.shift (by decide : 0 < 1) (by decide) z
    refine ⟨_,_,_,g,?_⟩
    rcases g.lesser_of (v := 12) (by decide) (by decide) hl hmono with he|⟨a,b,hf,hab,ha,ho⟩
    · exact Or.inl he
    have hk := ha
    rcases angles ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hs
    · contradiction
    · exact .inr (.inr (.inl ⟨hf,half g hf ho⟩))
    · exact .inr (.inr (.inr (.inl ⟨hf,ho⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨hf,ho⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hf,ho⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hf))))))
    obtain ⟨_,_,_,_,hl,_⟩ := hk
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,_,hf,hs,hl⟩))))))
  obtain ⟨_,z,hz,hd⟩ := h.possible r (by decide) (not_exists.mp hs)
  have hlt := lt_of_le_of_ne ((order_le_degree _ z).trans_eq r.degree) (not_exists.mp hs z)
  have h₀ : (edge 33 P 1 1).rootMultiplicity z = 54 := by omega
  have g := h.shift (by decide : 0 < 1) (by decide) z
  have hl := hp.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) z)
  refine ⟨_,_,_,g,.inr (.inl ⟨g.frame (by decide) (by decide) (by decide) (by decide) hl,?_⟩)⟩
  simp only [edge,Nat.cast_one,mul_one] at hz h₀ ⊢
  have hn : (faceCol (dir 1 1) (↑(2*33:ℕ)) P).rootMultiplicity (0+z) ≠ 0 := by
    rw [zero_add]
    exact hz.ne'
  exact (Poles.OuterOrders.diagonal_shift (z := 0) hp z hn).trans (by rw [zero_add]; exact h₀)

end J2.Seventeen378

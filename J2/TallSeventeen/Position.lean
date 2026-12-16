module

public import J2.Seventeen.Outside.Thirds

/-! # The seven possible directions for the column of height twenty-seven -/

@[expose] public section
noncomputable section
namespace J2.TallSeventeen
open Polynomial Residue Seventeen

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {z J : K}
  {a b k : ℕ} {M : ℕ → ℕ → K}

def Angles (a b : ℕ) : Prop :=
  (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨
  (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 5) ∨ (a = 2 ∧ b = 7)

theorem angles (h : Possible 27 a b) : Angles a b := by
  obtain ⟨k,ha,hb,hc,hl,hu,hk,hlk,hs,hd⟩ := h
  have hw : b ≤ 9 := by have := Nat.le_mul_of_pos_right b hk; omega
  have ht : ∀ a : Fin 18, ∀ b : Fin 10, ∀ k : Fin 9, 0 < a.val → 0 < b.val →
      a.val.Coprime b.val → 12*b.val < 54*a.val → a.val < 2*b.val → 0 < k.val →
      (b.val+k.val ≤ 9 ∨ b.val*k.val ≤ 9) →
      54*a.val-12*b.val ∣ (2*b.val-a.val)*(6*k.val) → Angles a.val b.val := by
    unfold Angles
    decide +kernel
  exact ht ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ ha hb hc hl hu hk (by dsimp; omega) hd

theorem upper (a b : ℕ) (h : Possible 27 a b) : a ≤ b := by
  have := angles h
  unfold Angles at this
  omega

def Position (P : Plane K) : Prop :=
  Level (dir 12 3) P 54 ∨
  (Frame 27 P 1 1 ∧ (edge 27 P 1 1).rootMultiplicity 0 = 42) ∨
  (Frame 27 P 1 2 ∧ (edge 27 P 1 2).rootMultiplicity 0 = 30) ∨
  (Frame 27 P 2 3 ∧ (edge 27 P 2 3).rootMultiplicity 0 < 54) ∨
  (Frame 27 P 2 5 ∧ (edge 27 P 2 5).rootMultiplicity 0 < 54) ∨
  Frame 27 P 1 3 ∨ Frame 27 P 1 4 ∨ Frame 27 P 2 7

variable [CharZero K] [IsAlgClosed K] (h : Column 27 4 P Q R H J)
include h

theorem half (r : Frame 27 P 1 2) (ho : (edge 27 P 1 2).rootMultiplicity 0 < 54) :
    (edge 27 P 1 2).rootMultiplicity 0 = 30 := by
  have hn (x : K) : (edge 27 P 1 2).rootMultiplicity x ≠ 54 := by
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

theorem position : ∃ U V W, Column 27 4 U V W H J ∧ Position U := by
  obtain ⟨P,Q,R,h,hp⟩ := h.lower_of upper (by decide : 1 ≤ 4) le_rfl h.table.first
  have r := h.frame (by decide : 0 < 1) (by decide : 0 < 1) (by decide) (by decide) hp
  by_cases hs : ∃ z, (edge 27 P 1 1).rootMultiplicity z = 54
  · obtain ⟨z,hz⟩ := hs
    have hh : PureRow (dir 1 1) P 54 z := full_multiplicity r.ne r.degree hz
    obtain ⟨hl,hmono⟩ := hh.translate hp (by decide) (n := 1) rfl
    have g := h.shift (by decide : 0 < 1) (by decide) z
    refine ⟨_,_,_,g,?_⟩
    rcases g.lesser_of (v := 12) (by decide) (by decide) hl hmono with he|⟨a,b,hf,hab,ha,ho⟩
    · exact Or.inl he
    rcases angles ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · contradiction
    · exact .inr (.inr (.inl ⟨hf,half g hf ho⟩))
    · exact .inr (.inr (.inr (.inr (.inr (.inl hf)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hf))))))
    · exact .inr (.inr (.inr (.inl ⟨hf,ho⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨hf,ho⟩))))
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hf))))))
  obtain ⟨_,z,hz,hd⟩ := h.possible r (by decide) (not_exists.mp hs)
  have hlt := lt_of_le_of_ne ((order_le_degree _ z).trans_eq r.degree) (not_exists.mp hs z)
  have h₀ : (edge 27 P 1 1).rootMultiplicity z = 42 := by omega
  have g := h.shift (by decide : 0 < 1) (by decide) z
  have hl := hp.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) z)
  refine ⟨_,_,_,g,.inr (.inl ⟨g.frame (by decide) (by decide) (by decide) (by decide) hl,?_⟩)⟩
  simp only [edge,Nat.cast_one,mul_one] at hz h₀ ⊢
  have hn : (faceCol (dir 1 1) (↑(2*27:ℕ)) P).rootMultiplicity (0+z) ≠ 0 := by
    rw [zero_add]
    exact hz.ne'
  exact (Poles.OuterOrders.diagonal_shift (z := 0) hp z hn).trans (by rw [zero_add]; exact h₀)

end J2.TallSeventeen

module

public import J2.Small360.Path

/-! # A translated terminal triple as a two-slot block -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V G W R : Plane K}
  {z J u t c w d q : K} {f g L p : K[X]} {v i j a b m n k l : ℕ}

def Narrow (P Q : Plane K) (z : K) (p : K[X]) (v : ℕ) : Prop :=
  ∀ {G : Plane K} {j i : ℕ} {w : K}, j ≤ 4 → Depth z p j G →
    Value (center z P) (center z (G*Q)) 6 128 i w →
    (2*i < 12*v+3*v*j → w = 0) ∧
    (2*i = 12*v+3*v*j → j ≤ 2 → (w ≠ 0 ↔ j ≠ 1))

variable [CharZero K] [IsAlgClosed K]

theorem Child.narrow_of (h : Child P Q f u J v) (hz : f.rootMultiplicity z = 3)
    (hc : v = 1 ∧ a = 3 ∧ b = 2 ∧ m = 1 ∨
      v = 2 ∧ a = 3 ∧ b = 1 ∧ m = 1 ∨ v = 3 ∧ a = 9 ∧ b = 2 ∧ m = 3) :
    ∃ p : K[X], p.eval 0 = z ∧ Narrow P Q z p v := by
  have hs := h.chart hz (by decide)
  have hb : b = 1 ∨ b = 2 := by omega
  obtain ⟨U,V,path,g,t⟩ := hs.forced (a := a) (b := b)
    (terminal h.index (Or.inr rfl))
    (by rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
    (by rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
  obtain ⟨α,F,hF⟩ := path.drift
  obtain ⟨L,hl,hL,_⟩ := h.factor hz
  have he := t.endForm g path h.first h.second (h.centered z) hl (d := m)
    (by rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide) (by omega)
    (by rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide)
  have hn : (b:K)*J/m ≠ 0 := div_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr t.bp.ne') h.jn) (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨r,hr,he'⟩ := reduce_terminal he hL hn hb
  obtain ⟨p,hp,hh⟩ := line_end t.ap hb hr z α F
  refine ⟨p,hp,?_⟩
  intro G j i w hj hd hv
  obtain ⟨W,hw,c,hc',hW⟩ := hd.travel t.ap t.bp hh
  have ht : a*6+(a*9+a*j+1) ≤ b*128 := by
    rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> omega
  constructor
  · intro hi
    exact hF.early hv (by decide) t.ap t.bp t.first t.second ⟨_,hw⟩
      (by rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> omega) (by omega)
  intro hi hj'
  obtain ⟨R,hR,h₅,hv'⟩ := hF.leading hv (by decide) t.ap t.bp t.first t.second hw
    (by rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> omega) ht he.da
  rw [map_mul,map_pow,map_sub,border_y,border_C,hW,mul_comm _ (C c),mul_assoc] at hv'
  have hm := amp_shift (Amplitude.of_lead he.da (by decide) hR h₅ hv') r
  rw [mul_comp,C_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right] at hm
  exact three_terms he' hL hn hc' hj' hm

theorem Child.narrow (h : Child P Q f u J v) (hz : f.rootMultiplicity z = 3) :
    ∃ p : K[X], p.eval 0 = z ∧ Narrow P Q z p v := by
  rcases h.index with rfl|rfl|rfl
  · exact h.narrow_of hz (.inl ⟨rfl,rfl,rfl,rfl⟩)
  · exact h.narrow_of hz (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩))
  exact h.narrow_of hz (.inr (.inr ⟨rfl,rfl,rfl,rfl⟩))

end J2.Small360

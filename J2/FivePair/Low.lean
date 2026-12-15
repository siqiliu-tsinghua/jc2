module

public import J2.FivePair.Choice

/-! # The two low moments of the first and second powers -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable [CharZero K] [IsAlgClosed K] {q : ℕ} {u₀ : ℤ}

theorem fifth (g : Data 4 5 4 3 12 1 P Q R f J) (h : Hills P 48 16) (hj : j < 2) (N : ℕ) :
    AtIndex P (y K^j*Q) 48 N 5 0 := by
  rcases h with hp|hp
  · exact probe (by decide) g.table g.source (by decide) (by decide) rfl rfl (q := 4)
      rfl (by decide) (h := 1) (by decide) (b := 2) (by decide) (by decide) hp
      ((bound_y K _).pow _) ((bound_y K _).pow _) (.inr ⟨by decide,.inl (by omega)⟩) N
  apply probe (by decide) g.table g.source (by decide) (by decide) rfl rfl (q := 4)
    rfl (by decide) (h := 1) (by decide) (b := 1) le_rfl (by decide) g.table.first
    ((bound_y _ _).pow _) ((bound_y _ _).pow _) _ N
  refine .inr ⟨by decide,?_⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact .inl le_rfl
  refine .inr ⟨rfl,fun b => ?_⟩
  rw [Nat.cast_one,show faceCol (dir 1 1) 1 (y K^1) = X^1 from power_face K 1]
  exact ⟨(hp b).1,fun he => by rw [(hp b).2 he]; simp⟩

theorem ninth (g : Data 4 5 4 3 12 1 P Q R f J) (h : Hills P 48 16) (hj : j < 2) (N : ℕ) :
    AtIndex (P^2) (y K^j*Q^2) 96 N 9 0 := by
  have hd (b : ℕ) : Level (dir b 1) (y K^j) j := (bound_y K _).pow _
  obtain ⟨T,t⟩ := table g.table.monic (by decide) (by decide : 0 < 1) g.table.first
    (n := 60*2) (Q := Q^2) (level_pow g.table.second 2)
  obtain ⟨S,u⟩ := t.power_table (by decide : 0 < 2) (by decide) (by decide) (hd 1)
  refine ⟨_,_,u.forward N,?_⟩
  by_contra hn
  have hs := g.table.source g.source (by decide) (E' := 32) (F' := 40) rfl rfl
  rcases h with hp|hp
  · obtain ⟨V,hV,hv⟩ := t.tilt_power u (hd 1) (hd 2) hp (by decide) (u := 1) rfl hn
      (d := 16+j) (by norm_num; omega) (l := 127+j) (by norm_num; omega) 256
    obtain ⟨ht,he⟩ := Residue.tilt g.table.first hp (u := 1) rfl
    have hh := hs.change (by decide) (by decide) ht
    rw [he] at hh
    rw [g.table.invert_power,map_pow (zoom 1 2)] at hV
    have hw := hV.rational_global (E := 2*16) (by decide) (by norm_num; omega) hv
      (((hh.power 2).denominator (by decide : 0 < 2)).multiply _) (by decide)
    norm_num at hw
    omega
  have ht := u.reverse 256
  have hq : invert 1 (j+60*2) (y K^j*Q^2) = y K^j*(invert 1 60 Q)^2 := by
    rw [← g.table.invert_power]
    have h₀ : invert 1 j (y K^j) = y K^j := by
      simpa [invert] using reindex_ypow K (dir 1 1) j
    conv_rhs => lhs; rw [← h₀]
    unfold invert
    rw [Nat.cast_add,add_mul]
    exact (hd 1).reindex_mul t.second 1
  have hr : invert 1 (2*(4*12)) (P^2) = (invert 1 48 P)^2 := g.table.first.reindex_pow 1 2
  rw [hq,hr] at ht
  have hv := (u.reverse_entry (u := 16+j) (i := 9) (by norm_num; omega)).trans_ne hn
  by_cases hj' : j = 0
  · subst j
    have := ht.rational_global (by decide) (by decide) hv
      (((hs.power 2).denominator (by decide : 0 < 2)).multiply _) (by decide)
    norm_num at this
  have hz := ht.kill_factor (by decide) (i := 16+j) (by omega)
    ((hs.power 2).denominator (by decide : 0 < 2)) (by decide) (by omega) (by
      intro z
      have h₁ : border (invert 1 48 P) = faceCol (dir 1 1) 48 P := g.table.first.border_reindex 1
      have hd : border (invert 1 48 P) ≠ 0 := (g.table.monic.invert g.table.first).border_ne
      rw [map_pow,order_pow hd,h₁]
      have h₂ : (faceCol (dir 1 1) 48 P).rootMultiplicity z ≤ 32 := (hp z).1
      exact ⟨by omega,fun he => by
        have hm := (hp z).2 (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he)
        simp [hm,hj']⟩)
  exact hv hz

end J2.FivePair

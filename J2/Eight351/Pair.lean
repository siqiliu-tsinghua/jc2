module

public import J2.Eight351.Cases
public import J2.Octuple.Eight

/-! # Eight independent residues from a pair of octuple roots -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R Z : Plane K} {f M : K[X]} {J z r : K}

open Octuple Minors

theorem pair (h : Poles.Data 2 3 3 2 30 4 P Q R f J)
    (hs : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hc : (group f 8).card = 2) : False := by
  obtain ⟨z,w,hne,he⟩ := Finset.card_eq_two.mp hc
  have h₈ (a : K) : f.rootMultiplicity a = 8 ↔ a = z ∨ a = w := by
    rw [← mem_group (by decide : 0 < 8),he,Finset.mem_insert,Finset.mem_singleton]
  have hz := (h₈ z).mpr (.inl rfl)
  have hw := (h₈ w).mpr (.inr rfl)
  have u := h.toFace
  have hp : Octuple.Pair P Q 60 z w := by
    refine ⟨by decide,hne,?_,?_,?_,u.source⟩
    · rw [h.first,order_pow h.monic.ne_zero,hz]
    · rw [h.first,order_pow h.monic.ne_zero,hw]
    intro t h₁ h₂
    rw [h.first,order_pow h.monic.ne_zero]
    have := (hs t).resolve_right (fun ht => ((h₈ t).mp ht).elim h₁ h₂)
    omega
  obtain ⟨μ,h₁⟩ := local_block u hz hne
  obtain ⟨ν,h₂⟩ := local_block u hw hne.symm
  have ht : Residue.Table P Q R 60 90 4 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hd := (hp.full h₁ h₂ (forward_table hT) rfl).2
  have hr : Source (invert 4 60 P) (invert 4 90 Q) 234 351 2 :=
    ht.source hp.source (by decide) (by decide) (by decide)
  exact hd (ceiling ht hT (by decide) (k := 124) (by decide)
    (MomentOrder.ratio_of_source hr) (by decide)
    (I := (Fin.val : Fin 8 → ℕ)) (J := Fin.val) (d := 7)
    (fun r => by omega) (fun s => by omega)
    (i := 32) (j := 1184) (by simp [Fin.sum_univ_succ]) (by decide))

end J2.Eight351

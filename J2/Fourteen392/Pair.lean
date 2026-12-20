module

public import J2.Fourteen392.Eight
public import J2.Poles.Nodes
public import J2.Approx.Lift
public import J2.Residue.LevelZero

/-! # Isolating the fourfold and eightfold points by low degree weights -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}

namespace Column

variable (h : Column 91 P Q f J)
include h

theorem select (hz : f.rootMultiplicity z = k) (hk : k = 4 ∨ k = 8)
    (hi : i = 16 ∨ i = 18) (hd : A.natDegree + 15 < i)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2 ∨
      (f.rootMultiplicity t = 4 ∧ (i = 16 ∨ A.eval t = 0))) :
    Value (center z P) (center z (vertical A)*(center z Q)^1) (3*k) 1024 i 0 := by
  have hg : Level (dir 1 1) (vertical A) A.natDegree := by
    simpa [Level] using Approx.vertical_bound A
  have hv : AtIndex P (vertical A*Q) 42 1024 i 0 :=
    above_level (γ := 1) (n := A.natDegree+56) h.hp (hg.mul h.hq)
      (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
      (by rw [h.first,natDegree_pow,h.degree]) (by decide) (by decide) (by omega)
  obtain ⟨B,R,hb,hr⟩ := hv
  have he := hb.border_of_degree (by decide) (h.monic.pow 3) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have ho : (border B).rootMultiplicity z = 3*k := by
    rw [he,order_pow h.monic.ne_zero,hz]
  rw [pow_one,← map_mul,← hr]
  apply hb.select_custom ho (by omega) (by omega) (by omega)
  intro t ht ht' v hv
  rw [he,order_pow h.monic.ne_zero] at hv ht'
  rcases hl t ht with hh|⟨hh,ha⟩
  · obtain ⟨_,_,hr,h₀,hv⟩ := hv
    by_contra hn
    have hs := hr.power_weight ht' h₀ (by omega) (hv.trans_ne hn)
      ((h.source.multiple (vertical A)).centered t) (by omega)
    have := mul_le_mul_of_nonneg_right (show (↑(3*14:ℕ):ℤ)+i-↑(4*14:ℕ) ≤ 4 by omega)
      (Int.natCast_nonneg (3*f.rootMultiplicity t))
    omega
  rw [hh,map_mul] at hv
  apply (h.four hh hi (G := center t (vertical A)) (v := v) (by rw [pow_one]; exact hv)).mpr
  rwa [border_center,border_vertical,eval_comp,eval_add,eval_X,eval_C,zero_add]

theorem no_eight (hz : f.rootMultiplicity z = 8)
    (hl : ∀ t, f.rootMultiplicity t ≤ 2 ∨ f.rootMultiplicity t = 4 ∨
      f.rootMultiplicity t = 8 ∨ f.rootMultiplicity t = 12) : False := by
  have hv := h.select hz (.inr rfl) (i := 16) (.inl rfl) (A := 1) (by simp) (by
    intro t ht
    have := Cover.two_orders h.monic.ne_zero ht
    rw [h.degree,hz] at this
    specialize hl t
    omega)
  have hh := (h.eight hz hv).mp rfl
  simp at hh

theorem no_four (hz : f.rootMultiplicity z = 4)
    (hl : ∀ t, f.rootMultiplicity t ≤ 2 ∨ f.rootMultiplicity t = 4 ∨
      f.rootMultiplicity t = 8 ∨ f.rootMultiplicity t = 12) : False := by
  have hm := (mem_group (by decide : 0 < 4)).mpr hz
  let A := nodes ((group f 4).erase z)
  have ha : A.natDegree ≤ 2 := by
    obtain ⟨M,hM,hf,_⟩ := group_factor h.monic (by decide : 0 < 4)
    have ht := h.degree
    rw [hf,natDegree_mul ((nodes_monic _).pow 4).ne_zero hM.ne_zero,
      natDegree_pow,nodes_degree] at ht
    unfold A
    rw [nodes_degree,Finset.card_erase_of_mem hm]
    omega
  have hv := h.select hz (.inl rfl) (i := 18) (.inr rfl) (A := A) (by omega) (by
    intro t ht
    have := Cover.two_orders h.monic.ne_zero ht
    rw [h.degree,hz] at this
    rcases hl t with ht'|ht'|ht'|ht'
    · exact .inl ht'
    · refine .inr ⟨ht',.inr ?_⟩
      have hu := Finset.mem_erase.mpr ⟨ht,(mem_group (by decide : 0 < 4)).mpr ht'⟩
      simp [A,nodes_split hu]
    · exact (h.no_eight ht' hl).elim
    · omega)
  have hh := ((h.four hz (.inr rfl) hv).mp rfl).resolve_left (by decide)
  rw [border_center,border_vertical,eval_comp,eval_add,eval_X,eval_C,zero_add] at hh
  exact nodes_eval (Finset.notMem_erase _ _) hh

end Column

theorem _root_.J2.ThreeNinetyFive.track9
    (g : Routed P Q H z 3 4 84 14 84 14 7 1 14 6 4 ⟨84,7,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h,hz,hl⟩ := input g (i := 91) (by decide)
  exact h.no_four hz hl

theorem _root_.J2.ThreeNinetyFive.track10
    (g : Routed P Q H z 3 4 84 14 84 14 7 1 14 6 8 ⟨84,7,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h,hz,hl⟩ := input g (i := 91) (by decide)
  exact h.no_eight hz hl

end J2.Fourteen392

module

public import J2.High360.Spot
public import J2.SixteenFive.End

/-! # The sixteenth order position -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

open Minors Hankel
variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J δ : K} {f g A B T L : K[X]} {m n i j l k : ℕ} {M : ℕ → K[X]}
variable [CharZero K] [IsAlgClosed K]
open SixteenFive Cluster

theorem Spot.input (h : Spot 16 P Q R f J M) :
    ∃ U V : Plane K, ∃ g J u a, Model U V g J u ∧ SplitData P Q U V a := by
  have hc := h.at_zero h.order (by decide)
  have hp : Parent P 2 8 2 := by
    have he := GD.degree_sum f
    rw [h.degree] at he
    have h₀ : (0:K) ∈ f.roots.toFinset :=
      (GD.root_mem h.monic.ne_zero).mpr (by rw [h.order]; decide)
    rw [← Finset.add_sum_erase _ _ h₀,h.order] at he
    obtain ⟨z,hz⟩ : (f.roots.toFinset.erase 0).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at he
      contradiction
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hz
    have hd : f.rootMultiplicity z ∣ 2 := by
      have := (GD.root_mem h.monic.ne_zero).mp hm
      have := h.light z hn
      interval_cases f.rootMultiplicity z <;> decide
    have hi : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
    simpa only [hi,AlgHom.id_apply] using
      (parent_of_order (D := 8) (by decide) h.monic.ne_zero h.first hd 0)
  obtain ⟨H,L,t,c,s,_,ho,hl⟩ := unique_split hc hp (by decide +kernel)
    (show live 2 3 8 3 2 0 1 16 = [⟨5,11,8,28,5,[1]⟩] by decide +kernel) (by decide)
  obtain ⟨a,b,J,ha,hb,g⟩ := normalized_child hc t c s
  refine ⟨_,_,_,_,_,_,model g ho hl ?_ ?_,split_data t ha hb⟩
  · have he : Grid (focus 5 11 32 P) 5 11 (-((5:ℤ)*32)) := by
      simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
        Nat.mul_zero,mul_zero,zero_sub,mul_one] using! (grid_one P).zero_child t.first
    exact (he.character (by decide) (by decide) (by decide)).scale a
  have he : Grid (focus 5 11 48 Q) 5 11 (-((5:ℤ)*48)) := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
      Nat.mul_zero,mul_zero,zero_sub,mul_one] using! (grid_one Q).zero_child t.second
  exact (he.character (by decide) (by decide) (by decide)).scale b

theorem Spot.sixteen (h : Spot 16 P Q R f J M) : False := by
  obtain ⟨U,V,g,J',u,a,hg,hs⟩ := h.input
  obtain ⟨T,ht⟩ := central hg.toFace hg.zero hg.column
  have hv := h.selected (.inr rfl) (h.table 6 (by decide)) (i := 11) (by decide)
  obtain ⟨δ,hd⟩ := hg.correction (hs.value (by decide) hv rfl)
  refine h.blocked (.inr rfl) (nonzero ht hd hg.jn hg.unit hs.unit) ?_
  intro j i v hj hi hv
  by_cases he : 11*i < 85+5*j
  · rw [hs.lower hj hv he,ite_eq_right (by omega)]
  let l := 11*i-(85+5*j)
  have hl : l+(85+5*j) = 11*i := by unfold l; omega
  have hx := hg.combine ht hd hj (by omega) (hs.value hj hv hl)
  split
  next he =>
    rw [ite_eq_left (by omega),show l = 3+j/2 by omega] at hx
    simp only [moment,show (j/2 = 3) ↔ (j = 6) by omega]
    have := hs.unit
    field_simp
    linear_combination hx
  rw [ite_eq_right (by omega)] at hx
  exact (mul_eq_zero.mp hx).resolve_left hs.unit

theorem track111 (g : Routed P Q H z 2 3 96 24 88 24 4 1 8 3 16
    ⟨88,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := spot g (by decide +kernel)
  exact h.sixteen

end J2.High360

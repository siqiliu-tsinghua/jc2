module

public import J2.ThreeEightyNine.Terminal
import J2.Residue.RationalWeight
import J2.Residue.DoubleMoment
import J2.MomentOrder.Ceiling

/-! # Separating each triple root before reading the first derivative -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V W G : Plane K} {f g F S : K[X]} {x₁ x₂ x₃ a b c d e p q r s u v w z J : K} {i j : ℕ}

open scoped Classical

def Simple (f : K[X]) := ∀ z : K, f.rootMultiplicity z ≠ 3 → f.rootMultiplicity z ≤ 1

theorem light (h : Face 5 7 5 4 10 P Q f J) (hi : i ≤ 8)
    (hv : Value (center z (P^4)) (center z (G*Q^3)) (20*1) 220 i v) : v = 0 := by
  have hp : PowerSource P (G*Q^3) 25 105 4 :=
    ⟨Q,35,3,dvd_mul_left _ _,rfl,h.source⟩
  obtain ⟨_,_,hh,hq,hr⟩ := hv
  by_contra hn
  have := hh.rational_weight (by decide) hq (by omega : i+2*100 < 220)
    (hr.trans_ne hn) ((hp.denominator (by decide : 0 < 4)).centered z) (by decide)
  omega

theorem group_sum (h : Face 5 7 5 4 10 P Q f J) (hs : Simple f)
    (hi : i ≤ 8) (hw : AtIndex (P^4) (G*Q^3) (20*10) 220 i v) :
    ∃ d : K → K, (∑ z ∈ group f 3, d z) = v ∧ ∀ z ∈ group f 3,
      Read P Q z G i (d z) := by
  obtain ⟨d,he,hr⟩ := hw.root_sum (c := 1)
    (by rw [map_one,one_mul,map_pow,h.first,← pow_mul]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  refine ⟨d,?_,?_⟩
  · rw [← he]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have ht := (GD.root_mem h.monic.ne_zero).mp hz
    have hv := hr z ((rootMultiplicity_pos h.monic.ne_zero).mp ht)
    have hl := hs z (mt (mem_group (by decide)).mpr hn)
    rw [show f.rootMultiplicity z = 1 by omega] at hv
    exact light h hi hv
  intro z hz
  have hl := (mem_group (by decide)).mp hz
  have hv := hr z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rw [hl] at hv
  exact hv

omit [CharZero K] [IsAlgClosed K] in
theorem reverse (h : Data 5 7 5 4 10 6 P Q R f J) :
    Moment.Ratio (invert 6 200 (P^4)) (invert 6 210 (Q^3)) 1100 1155 2 := by
  have ht := h.table.source h.toFace.source (by decide) (E' := 275) rfl (F' := 385) rfl
  have hp : invert 6 200 (P^4) = (invert 6 50 P)^4 := h.table.first.reindex_pow 1 4
  have hq : invert 6 210 (Q^3) = (invert 6 70 Q)^3 := h.table.invert_power 3
  have ho : Moment.Order (invert 6 50 P) (invert 6 70 Q) 275 385 2 := by
    obtain ⟨u,hu⟩ := ht
    rw [Moment.Order,hu]
    exact dvd_mul_left _ _
  rw [hp,hq]
  exact (ho.power 3).denominator (by decide : 0 < 4)

theorem test_row (h : Data 5 7 5 4 10 6 P Q R f J) (hs : Simple f)
    (hc : (group f 3).card ≤ 3) (hg : g.Monic)
    (hi : i = 7 ∧ g.natDegree ≤ 2 ∨ i = 8 ∧ g.natDegree ≤ 4) :
    AtIndex (P^4) (vertical g*Q^3) 200 220 i 0 := by
  obtain ⟨S,hS⟩ := table (h.table.monic.pow 4) (by decide) (by decide)
    (level_pow h.table.first 4) (level_pow h.table.second 3)
  refine MomentOrder.reverse_test hS (by decide) (by decide) (reverse h)
    (E := 100) (F := 105) rfl rfl (by decide) rfl hg (by omega) ?_
  intro p hp j hj
  by_cases hj' : j < 7
  · refine ⟨X^p,monic_X_pow _,natDegree_X_pow _,?_⟩
    intro d hv
    obtain ⟨b,hb,hl⟩ := group_sum h.toFace hs (by omega) hv
    rw [← hb]
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨U,V,ht⟩ := terminal h.toFace ((mem_group (by decide)).mp hz)
    exact ht.early hj' (hl z hz)
  have he : j = 7 := by omega
  subst j
  let F := nodes (group f 3)
  have hf : F.Monic := nodes_monic _
  have hd : F.natDegree = (group f 3).card := nodes_degree _
  refine ⟨F*X^(p-F.natDegree),hf.mul (monic_X.pow _),?_,?_⟩
  · rw [hf.natDegree_mul (monic_X.pow _),natDegree_X_pow]; omega
  intro d hv
  obtain ⟨b,hb,hl⟩ := group_sum h.toFace hs (by decide) hv
  rw [← hb]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨U,V,ht⟩ := terminal h.toFace ((mem_group (by decide)).mp hz)
  apply ht.seventh _ (hl z hz)
  simp [F,nodes_split hz]

theorem zero_seventh (h : Data 5 7 5 4 10 6 P Q R f J) (hs : Simple f)
    (hc : (group f 3).card ≤ 3) (hz : z ∈ group f 3) :
    Value (center z (P^4)) (center z (Q^3)) 60 220 7 0 := by
  let L := nodes ((group f 3).erase z)
  have hn : L.eval z ≠ 0 := nodes_eval (Finset.notMem_erase _ _)
  have hd : L.natDegree ≤ 2 := by rw [nodes_degree,Finset.card_erase_of_mem hz]; omega
  have hh := test_row h hs hc (nodes_monic _) (.inl ⟨rfl,hd⟩)
  obtain ⟨d,hsum,hw⟩ := group_sum h.toFace hs (by decide) hh
  have h₀ : d z = 0 := by
    rw [← hsum]
    symm
    refine Finset.sum_eq_single_of_mem z hz fun t ht hn => ?_
    obtain ⟨U,V,h'⟩ := terminal h.toFace ((mem_group (by decide)).mp ht)
    apply h'.seventh _ (hw t ht)
    simp [nodes_split (Finset.mem_erase.mpr ⟨hn,ht⟩)]
  have hcst := test_row h hs hc (monic_one (R := K)) (.inl ⟨rfl,by simp⟩)
  obtain ⟨b,_,hb⟩ := group_sum h.toFace hs (by decide) hcst
  have ht : Value (center z (P^4)) (center z (Q^3)) 60 220 7 (b z) := by
    simpa [Read] using hb z hz
  have hv : Read P Q z (vertical (L+C (-L.eval z))) 7 (d z + (-L.eval z)*b z) := by
    have he := Value.add (hw z hz) (ht.pad (-L.eval z) 0)
    simpa only [Read,L,map_add,vertical_C,add_mul,map_mul,center,subst_C,pow_zero,
      one_mul] using he
  obtain ⟨U,V,hu⟩ := terminal h.toFace ((mem_group (by decide)).mp hz)
  have hz' := hu.seventh (by simp) hv
  rw [h₀,zero_add] at hz'
  simpa only [(mul_eq_zero.mp hz').resolve_left (neg_ne_zero.mpr hn)] using ht

end J2.ThreeEightyNine.Triples

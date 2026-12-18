module

public import J2.Twenty345.Twins.Phase

/-! # The two fibres and the complementary sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {w : ResidueField A} {B : Polynomial A}

structure Grid (s : Finset ι) (x : ι → A) (m : ι → ℕ) (z w : ResidueField A) : Prop where
  ne : z ≠ w
  left : Shape (fibre s (red x) z) m 2 1 2 0
  right : Shape (fibre s (red x) w) m 2 1 2 0
  complement : s \ fibre s (red x) z = fibre s (red x) w ∪ fibre s m 0

theorem outside (hs : Shape s m 4 2 4 (num s m 0)) (hn : z ≠ w)
    (hz : Shape (fibre s (red x) z) m 2 1 2 0)
    (hw : Shape (fibre s (red x) w) m 2 1 2 0) :
    s \ fibre s (red x) z = fibre s (red x) w ∪ fibre s m 0 := by
  have hh (p : ResidueField A) (hp : Shape (fibre s (red x) p) m 2 1 2 0) :
      Disjoint (fibre s (red x) p) (fibre s m 0) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    have hm : i ∈ fibre (fibre s (red x) p) m 0 := mem_fibre.mpr ⟨hi,(mem_fibre.mp hi').2⟩
    rw [Finset.card_eq_zero.mp hp.extra] at hm
    exact Finset.notMem_empty _ hm
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨hi,hx⟩ := mem_fibre.mp h
      exact Finset.mem_sdiff.mpr ⟨hi,fun h' => hn ((mem_fibre.mp h').2.symm.trans hx)⟩
    exact Finset.mem_sdiff.mpr ⟨(mem_fibre.mp h).1,fun h' =>
      Finset.disjoint_left.mp (hh z hz) h' h⟩
  rw [Finset.card_union_of_disjoint (hh w hw),Finset.card_sdiff_of_subset (fibre_sub _ _ _),
    shape_card hs,shape_card hz,shape_card hw]
  unfold num
  omega

theorem grid (h : Halves s x m u B) : ∃ z w, Grid s x m z w := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp
    (show 0 < num s m 3 by rw [h.shape.triples];decide)
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  let z := red x i
  have hz := h.split z (Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨mem_fibre.mpr ⟨hi,rfl⟩,hm⟩⟩)
  have hc := num_sdiff m (fibre_sub s (red x) z) 3
  rw [hz.triples,h.shape.triples] at hc
  obtain ⟨j,hj⟩ := Finset.card_pos.mp
    (by omega : 0 < num (s \ fibre s (red x) z) m 3)
  obtain ⟨hj,hj'⟩ := mem_fibre.mp hj
  obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
  have hh : z ≠ red x j := fun e => hn (mem_fibre.mpr ⟨hj,e.symm⟩)
  have hw := h.split (red x j)
    (Finset.card_pos.mpr ⟨j,mem_fibre.mpr ⟨mem_fibre.mpr ⟨hj,rfl⟩,hj'⟩⟩)
  exact ⟨z,red x j,hh,hz,hw,outside h.shape hh hz hw⟩

namespace Grid
variable (h : Grid s x m z w)
include h

theorem swap (hs : Shape s m 4 2 4 (num s m 0)) : Grid s x m w z :=
  ⟨h.ne.symm,h.right,h.left,outside hs h.ne.symm h.right h.left⟩

theorem disjoint : Disjoint (fibre s (red x) w) (fibre s m 0) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  have hm : i ∈ fibre (fibre s (red x) w) m 0 := mem_fibre.mpr ⟨hi,(mem_fibre.mp hi').2⟩
  rw [Finset.card_eq_zero.mp h.right.extra] at hm
  exact Finset.notMem_empty _ hm

theorem sites :
    ClockReduction.sites (s \ fibre s (red x) z) (red x) =
      (X-C w)^5*part s (red x) m 0 := by
  rw [h.complement,ClockReduction.sites,Finset.prod_union h.disjoint]
  rw [← ClockReduction.sites,sites_fibre,shape_card h.right]
  rfl

theorem weight :
    (weighted (s \ fibre s (red x) z) x m).map (residue A) = (X-C w)^16 := by
  rw [weighted,h.complement,Finset.prod_union h.disjoint,Polynomial.map_mul,
    Polynomial.map_prod,Polynomial.map_prod]
  rw [Finset.prod_eq_one (s := fibre s m 0) (fun j hj => by
    rw [(mem_fibre.mp hj).2,show exponent 0 = 0 from rfl,pow_zero,Polynomial.map_one]),mul_one]
  have he := sum_exponent h.right.upper
  rw [shape_total h.right,h.right.triples] at he
  rw [show 16 = ∑ i ∈ fibre s (red x) w, exponent (m i) by omega,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,show residue A (x j) = w from (mem_fibre.mp hj).2]

end Grid

end J2.Twenty345.Twins

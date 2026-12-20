module

public import J2.FivePair.Matching
public import J2.PowerTrace.Budget
public import J2.Residue.UnitLeading
public import J2.Poles.WeightValue
public import J2.Residue.RootSum
public import J2.Path.Witness

/-! # First moments at the fivefold centers of the 4 to 5 route -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R H : Plane K} {f g A B l : K[X]} {J u v z t : K}
open scoped Classical

open GD MomentOrder

abbrev Five (P Q R : Plane K) (f : K[X]) (J : K) :=
  FullClass 4 5 4 3 16 5 5 1 P Q R f J

variable [CharZero K] [IsAlgClosed K]
namespace Five
variable (h : Five P Q R f J)
include h

theorem quiet {i n : ℕ} (hc : (group f 5).card ≤ n) (hi : i ≤ 6)
    (hb : budget 4 5 4 16 5 1 1 3 4 n i 256 = true) :
    Quiet (P^1) (Q^1) 256 i :=
  h.ratio (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 304) (F := 380) rfl rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 3 4) rfl hc (by omega) (by decide) (by omega) hb

theorem card : (group f 5).card = 3 := by
  have hc := h.count
  by_contra hn
  have hq := quiet h (n := 2) (by omega) (i := 6) le_rfl (by decide +kernel)
  obtain ⟨A,B,T,x,hf,hd,he,hv⟩ := h.read_ratio hq (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide : Nat.Coprime 3 4) rfl
    (d := 1) rfl (by decide) (w := 2) rfl (by decide)
  obtain ⟨_,_,ht⟩ := hf.compress (by norm_num [h.jn])
    (by decide) (by decide) (by decide) (q := 11) rfl
  rw [pow_one,pow_one] at hv
  exact TwoEighty.second_nonzero ht (a := 1) one_ne_zero hd he (by simpa)

theorem test :
    AtIndex P (vertical (nodes (group f 5)^2)*Q) 64 256 6 0 := by
  have he : (nodes (group f 5)^2).natDegree = 6 := by rw [natDegree_pow,nodes_degree,card h]
  have hs (j : ℕ) (hj : j < 6) : Quiet (P^1) (Q^1) 256 j := by
    apply quiet h (card h).le (by omega)
    interval_cases j <;> decide +kernel
  simpa only [pow_one] using ratio_test h.table (by decide) (by decide)
    h.source (by decide) (E' := 304) (F' := 380) rfl rfl (by decide)
    (by decide : 0 < 1) (q := 1) (i := 6) (N := 256) (by decide)
    he ((nodes_monic _).pow _) (by decide) hs

omit h in
theorem weights_of_test (h : Face 4 5 4 3 16 P Q f J)
    (hm : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 5)
    (ht : AtIndex P (vertical (nodes (group f 5)^2)*Q) 64 256 6 0) :
    ∃ W : K → K, (∑ z ∈ group f 5, W z) = 0 ∧
      ∀ z ∈ group f 5, Value (center z P)
        (center z (vertical (nodes (group f 5)^2)*Q)) 20 256 6 (W z) := by
  obtain ⟨W,hw,hv⟩ := ht.root_sum (c := 1) (r := 4) (m := 16)
    (by rw [h.first,map_one,one_mul]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  refine ⟨W,?_,?_⟩
  · rw [← hw]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have ho := (GD.root_mem h.monic.ne_zero).mp hz
    have he := (hm z).resolve_right (mt (mem_group (by decide)).mpr hn)
    obtain ⟨B,R,hR,hB,hr⟩ := hv z ((rootMultiplicity_pos h.monic.ne_zero).mp ho)
    by_contra ht
    have := hR.power_weight (by omega) hB (by decide) (hr.trans_ne ht)
      ((h.source.multiple _).centered z) (by omega)
    rw [show f.rootMultiplicity z = 1 by omega] at this
    omega
  intro z hz
  have he := (mem_group (by decide)).mp hz
  simpa only [he] using hv z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))

theorem weights :
    ∃ W : K → K, (∑ z ∈ group f 5, W z) = 0 ∧
      ∀ z ∈ group f 5, Value (center z P)
        (center z (vertical (nodes (group f 5)^2)*Q)) 20 256 6 (W z) :=
  weights_of_test h.toData.toFace h.masses (test h)

end Five

end J2.Sixteen380

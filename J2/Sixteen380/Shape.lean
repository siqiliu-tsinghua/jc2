module

public import J2.Sixteen380.Five
public import J2.Sixteen380.Eliminant

/-! # The light position and the translated clock -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R H : Plane K} {f g A B l : K[X]} {J u v z t : K}
open scoped Classical

open GD

theorem Five.shape_of_card [CharZero K] [IsAlgClosed K] (h : Face 4 5 4 3 16 P Q f J)
    (hh : (group f 5).card = 3) :
    ∃ t : K, f = nodes (group f 5)^5*(X-C t) ∧ t ∉ group f 5 ∧
      ∃ L : K[X], L.natDegree ≤ 8 ∧ FivePair.Relation (nodes (group f 5)) (X-C t) L 1 := by
  obtain ⟨M,hm,hf,hm'⟩ := group_factor h.monic (by decide : 0 < 5)
  have hd := h.degree
  conv_lhs at hd => rw [hf,((nodes_monic _).pow 5).natDegree_mul hm,natDegree_pow,nodes_degree,hh]
  let t := -M.coeff 0
  have he : M = X-C t := by
    simpa only [t,map_neg,sub_neg_eq_add] using hm.eq_X_add_C (by omega)
  rw [he] at hf
  have ht : t ∉ group f 5 := by
    intro hn
    have hi := hm' t
    rw [he,rootMultiplicity_X_sub_C,ite_eq_left ((mem_group (by decide)).mp hn)] at hi
    simp at hi
  obtain ⟨V,hV⟩ := h.clock
  have hv : nodes (group f 5)*(X-C t) ∣ V := by
    rw [mul_comm,nodes,← Finset.prod_insert ht (f := fun a => X-C a)]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hne =>
      pairwise_coprime_X_sub_C (s := id) Function.injective_id hne) ?_
    intro a ha
    apply dvd_iff_isRoot.mpr
    apply (hV.at_root _).1
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [hf]; simp [IsRoot]
    · exact (rootMultiplicity_pos h.monic.ne_zero).mp
        (by rw [(mem_group (by decide)).mp ha]; decide)
  obtain ⟨L,hl⟩ := hv
  have hn := hV.nonzero
  rw [hl] at hn
  have hd' : V.natDegree = 4+L.natDegree := by
    rw [hl,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      (nodes_monic _).natDegree_mul (monic_X_sub_C _),nodes_degree,hh,natDegree_X_sub_C]
  have hp := hV.degree (by rw [h.degree]; decide) (by omega)
  rw [h.degree] at hp
  refine ⟨t,hf,ht,L,by omega,?_⟩
  rw [hf,hl] at hV
  exact FivePair.relation hV

theorem Five.shape [CharZero K] [IsAlgClosed K] (h : Five P Q R f J) :
    ∃ t : K, f = nodes (group f 5)^5*(X-C t) ∧ t ∉ group f 5 ∧
      ∃ L : K[X], L.natDegree ≤ 8 ∧ FivePair.Relation (nodes (group f 5)) (X-C t) L 1 :=
  Five.shape_of_card h.toData.toFace (Five.card h)

theorem translate {d t x y z : K} {L : K[X]}
    (h : FivePair.Relation f (X-C t) L 1) (hf : f.comp (X+C t) = C d * cubic x y z) :
    FivePair.Relation (cubic x y z) X (C (-d)*L.comp (X+C t)) (-1) := by
  have he := congrArg (fun p : K[X] => p.comp (X+C t)) h
  have hd := congrArg derivative hf
  simp only [derivative_comp,derivative_C_mul,derivative_X,derivative_add,derivative_C,
    add_zero,one_mul] at hd
  simp only [derivative_X_sub_C,sub_comp,mul_comp,C_comp,hf,X_comp,one_comp,ofNat_comp,
    map_one,add_sub_cancel_right,hd] at he
  unfold FivePair.Relation
  rw [derivative_C_mul,derivative_comp]
  norm_num [map_ofNat] at he ⊢
  linear_combination -he

theorem linear_factor (h : u ≠ t) :
    (X-C u).comp (X+C t) = C (t-u)*(1-C (u-t)⁻¹*X) := by
  have he : (t-u)*(u-t)⁻¹ = -1 := by rw [← neg_sub u t,neg_mul,mul_inv_cancel₀ (sub_ne_zero.mpr h)]
  rw [sub_comp,X_comp,C_comp,mul_sub,← mul_assoc,← map_mul,he]
  simp only [map_sub,map_neg,map_one]
  ring

theorem root_shape [CharZero K] {a b c x y z : K} {L : K[X]}
    (ha : a ≠ t) (hb : b ≠ t) (hc : c ≠ t)
    (hL : L.natDegree ≤ 8)
    (h : FivePair.Relation ((X-C a)*((X-C b)*(X-C c))) (X-C t) L 1)
    (hx : x = -((a-t)⁻¹+(b-t)⁻¹+(c-t)⁻¹))
    (hy : y = (a-t)⁻¹*(b-t)⁻¹+(a-t)⁻¹*(c-t)⁻¹+(b-t)⁻¹*(c-t)⁻¹)
    (hz : z = -((a-t)⁻¹*(b-t)⁻¹*(c-t)⁻¹)) :
    ninth x y z = 0 ∧ tenth x y z = 0 := by
  have he := translate (d := (t-a)*(t-b)*(t-c)) (x := x) (y := y) (z := z) h (by
    rw [mul_comp,mul_comp,linear_factor ha,linear_factor hb,linear_factor hc]
    simp only [cubic,hx,hy,hz,map_neg,map_add,map_mul,map_one]
    ring)
  apply clock_rows _ he
  apply le_trans (natDegree_C_mul_le _ _)
  rw [natDegree_comp,natDegree_X_add_C,mul_one]
  exact hL

end J2.Sixteen380

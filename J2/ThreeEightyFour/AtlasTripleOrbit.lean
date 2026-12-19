module

public import J2.ThreeEightyFour.AtlasDirected
import J2.GD.OrbitCubic.Sum
import J2.Local.Equation

/-! # Reduction of the three double orbits to a cubic with three simple roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

open scoped Classical

omit [CharZero K] in
theorem orbit_square (ho : Orbits f L 4 0) (hf : f.Monic) (hl : Opposite.masses L = [2,2,2]) :
    ∃ A B : K[X], Orbits A B 4 0 ∧ A.Monic ∧ Opposite.masses B = [1,1,1] ∧ f = A^2 := by
  have hm : L.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp] at hf
    exact hf
  let B := nodes L.roots.toFinset
  have he : L = B^2 := by
    have h := (IsAlgClosed.splits L).eq_prod_roots_of_monic hm
    rw [Finset.prod_multiset_map_count] at h
    have hd (z : K) (hz : z ∈ L.roots.toFinset) : L.roots.count z = 2 := by
      rw [count_roots]
      simpa [hl] using (Opposite.masses_mem L).mpr ⟨z,hz,rfl⟩
    rw [h]
    unfold B nodes
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun x hx => by rw [hd x hx])
  have hr : B.roots.toFinset = L.roots.toFinset := by
    ext x
    rw [GD.root_mem (nodes_monic _).ne_zero,nodes_order]
    split <;> simp_all only [lt_self_iff_false,zero_lt_one]
  have hn : B.eval 0 ≠ 0 := fun hh => ho.nz (by rw [he,eval_pow,hh]; norm_num)
  refine ⟨expand K 4 B,B,⟨by decide,hn,by simp⟩,
    (monic_expand_iff (by decide : 0 < 4)).mpr (nodes_monic _),?_,by rw [ho.split,he]; simp⟩
  change Opposite.masses B = List.replicate 3 1
  rw [List.eq_replicate_iff]
  constructor
  · simpa [Opposite.masses,hr] using congrArg List.length hl
  intro i hi
  obtain ⟨z,hz,rfl⟩ := (Opposite.masses_mem B).mp hi
  rw [hr] at hz
  exact (nodes_order _ _).trans (ite_eq_left hz)

theorem Stage.three_doubles (h : Stage P Q f L J [2,2,2]) : False := by
  obtain ⟨A,B,ho,hm,hl,he⟩ := orbit_square h.orbit h.monic h.orders
  obtain ⟨S,hS⟩ := h.clock
  have hc : Clock 7 (2*4) (C 1*A^2) S 1 := by rw [map_one,one_mul,← he]; exact hS
  have hc' := hc.of_power (by decide) (by decide) hm.ne_zero one_ne_zero
  have hr : A.roots.toFinset = f.roots.toFinset := by
    ext x
    rw [Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots hm.ne_zero,
      mem_roots h.monic.ne_zero,IsRoot,IsRoot,he,eval_pow]
    simp
  obtain ⟨u,hs,hu⟩ := h.amplitudes
  refine GD.OrbitCubic.impossible hc' ho hm hl
    (div_ne_zero (neg_ne_zero.mpr h.jn) (by norm_num : (6:K) ≠ 0))
    (w := fun z => u (z^4)) ?_ (by intro _ _ _ _ h; rw [h]) ?_
  · have hn : (0:K) ∉ f.roots.toFinset := by
      rw [GD.root_mem h.monic.ne_zero,h.orbit.order_zero]; simp
    obtain ⟨g,hg,_,ht⟩ := h.orbit.representatives (w := fun z => u (z^4))
      (by intro _ _ _ _ h; rw [h])
    rw [hr,← Finset.erase_eq_of_notMem hn,ht]
    simp only [hg,hs,mul_zero]
  intro z hz
  obtain ⟨T,hT,ht⟩ := order_factor hm.ne_zero z
  rw [(GD.OrbitCubic.unit_order ho hl hz).2,pow_one] at hT
  rw [hr] at hz
  have hz' := (h.orbit.common_order (n := 2) (by simp [h.orders]) hz).2
  have hv := hu z hz
  rw [hz'] at hv
  have hh := h.cube hz' hv (T := T^2) (by rw [he,hT,mul_pow])
    (by rw [eval_pow]; exact pow_ne_zero _ ht)
  rw [eval_pow] at hh
  have hd : (derivative A).eval z = T.eval z := by rw [hT]; simp [derivative_mul]
  rw [hd]
  linear_combination hh/6

theorem Remaining.last_four (h : Remaining P Q f a b J) :
    ∃ U V H L, FourFork (center a P) (center a Q) U V H L [4,2] := by
  obtain ⟨l,U,V,H,L,hl,d⟩ := h.quarters
  simp only [squareList,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl
  · obtain ⟨_,_,_,_,_,hs⟩ := stage h d
    exact hs.one_double.elim
  · obtain ⟨_,_,_,_,hs,hg,ht⟩ := fifth_stage h d
    exact (hs.two_doubles h.an hg ht).elim
  · obtain ⟨_,_,_,_,_,hs⟩ := stage h d
    exact hs.three_doubles.elim
  exact ⟨_,_,_,_,d⟩

end J2.ThreeEightyFour.Atlas

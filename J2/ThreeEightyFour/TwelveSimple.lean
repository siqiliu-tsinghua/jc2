module

public import J2.ThreeEightyFour.TwelveThree
public import J2.ThreeEightyFour.TwelveTests
import J2.Poles.SimpleSquare

/-! # Simple residues and the six mixed moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

open scoped Classical

theorem Column.simple_value (h : Column P Q f J) (hz : z ∈ group f 1) :
    ∃ e : K, 6*e^2*((derivative f).eval z)^3 = J ∧
      ∀ (A L : K[X]) (d : ℕ) (v : K),
        Value (center z P) (center z (testWeight A L d*Q)) 2 128 7 v → v = A.eval z * e := by
  have he := (mem_group (by decide : 0 < 1)).mp hz
  have g := h.toFace.chart he (by decide)
  obtain ⟨T,R,ht,_⟩ := prepared (by rw [h.first]; exact h.monic.pow 2)
    (by rw [h.first,natDegree_pow,h.degree]) (by decide : 0 < 24) (show 0 < 128 by decide) Q
  have hv : AtIndex P Q 24 128 7 (entry R 7 (24-1)) := ⟨_,_,ht,rfl⟩
  obtain ⟨w,_,hw⟩ := hv.root_sum (r := 2) (m := 12) (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have ha := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rw [he] at ha
  refine ⟨w z,?_,?_⟩
  · have ha' := g.simple_square (α := 1) (β := 1)
      (by rw [h.first,map_one,one_mul]) (by rw [h.second,map_one,one_mul])
      h.equation he (by decide +kernel) (by decide : Nat.Coprime 7 2)
      (by decide) (d := 1) (by decide) (by decide) (by decide) ha
    simpa using ha'
  · intro A L d v hv
    rw [g.weight_value (by decide +kernel) (by decide : Nat.Coprime 7 2) (by decide)
      (i := 7) (by decide) (by decide) ha hv,weight_border]

omit [CharZero K] [IsAlgClosed K] in
theorem Column.split_roots (h : Column P Q f J) :
    f.roots.toFinset = group f 1 ∪ group f 3 ∧ Disjoint (group f 1) (group f 3) := by
  constructor
  · ext z
    rw [GD.root_mem h.monic.ne_zero,Finset.mem_union,mem_group (by decide : 0 < 1),
      mem_group (by decide : 0 < 3)]
    have := h.orders z
    omega
  · exact Finset.disjoint_left.mpr fun z hz hw => by
      rw [mem_group (by decide : 0 < 1)] at hz
      rw [mem_group (by decide : 0 < 3)] at hw
      omega

variable {s t : Finset K} {R : K[X]} {e u : K → K}

structure Mixed (s t : Finset K) (f R : K[X]) (J : K) (e u : K → K) : Prop where
  degree : R.natDegree ≤ 2
  nz : J ≠ 0
  simple : ∀ z ∈ t, 6*e z^2*((derivative f).eval z)^3 = J
  heavy : ∀ z ∈ s, u z ≠ 0
  weights : ∀ A : K[X], A.natDegree ≤ 5 →
    ∑ z ∈ t, A.eval z * e z = ∑ z ∈ s, u z * (derivative (A*R)).eval z

theorem Column.mixed (h : Column P Q f J) (a : Attached P Q) :
    ∃ R : K[X], ∃ e u : K → K, Mixed (group f 3) (group f 1) f R J e u := by
  obtain ⟨hp,hq⟩ := h.no_first a (h.three a)
  have ho : OddGap P 3 := by intro i hi hi'; rwa [show i = 1 by omega]
  have ho' : OddGap Q 3 := by intro i hi hi'; rwa [show i = 1 by omega]
  obtain ⟨_,R,hd,hr⟩ := h.sharp_third a ho ho'
  obtain ⟨L,d,ht⟩ := h.tests a (m := 5) (.inl ⟨.inr rfl,rfl⟩) ho
  choose! e he hv using fun z hz => h.simple_value (z := z) hz
  choose! u hu hw using fun z hz => h.contribution (z := z) hz (by decide : 3%2 = 1)
    (by decide) ho hr
  refine ⟨R,e,u,hd,h.jn,he,hu,?_⟩
  intro A hA
  obtain ⟨g,hs,hg⟩ := (ht A hA).root_sum (r := 2) (m := 12) (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  rw [h.split_roots.1,Finset.sum_union h.split_roots.2] at hs
  have h₁ : ∑ z ∈ group f 1, g z = ∑ z ∈ group f 1, A.eval z * e z := by
    apply Finset.sum_congr rfl
    intro z hz
    have hm := (mem_group (by decide : 0 < 1)).mp hz
    have hh := hg z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
    rw [hm] at hh
    exact hv z hz A L d _ hh
  have h₃ : ∑ z ∈ group f 3, g z =
      -∑ z ∈ group f 3, u z * (derivative (A*R)).eval z := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have hm := (mem_group (by decide : 0 < 3)).mp hz
    have hh := hg z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
    rw [hm] at hh
    rw [hw z hz A L d _ hh,neg_mul]
  rw [h₁,h₃,← sub_eq_add_neg] at hs
  exact sub_eq_zero.mp hs

omit [CharZero K] in
theorem Column.shape (h : Column P Q f J) :
    f = nodes (group f 3)^3 * nodes (group f 1) := by
  have hm := ((nodes_monic (group f 3)).pow 3).mul (nodes_monic (group f 1))
  have he (z : K) : f.rootMultiplicity z =
      (nodes (group f 3)^3 * nodes (group f 1)).rootMultiplicity z := by
    simp only [rootMultiplicity_mul hm.ne_zero,order_pow (nodes_monic _).ne_zero,
      nodes_order,nodes_order,mem_group (by decide : 0 < 3),mem_group (by decide : 0 < 1)]
    have := h.orders z
    split_ifs <;> omega
  symm
  exact eq_of_monic_of_dvd_of_natDegree_le h.monic hm
    (GD.dvd_of_orders h.monic.ne_zero fun z => (he z).le)
    (natDegree_le_of_dvd (GD.dvd_of_orders hm.ne_zero fun z => (he z).ge) h.monic.ne_zero)

theorem Column.six_sites (h : Column P Q f J) (a : Attached P Q) :
    let s := group f 3
    let t := group f 1
    s.card = 3 ∧ t.card = 3 ∧ Disjoint s t ∧
      (∃ M : K[X], ∃ c : K, Model 3 (nodes s) (nodes t) M c) ∧
      (∃ R : K[X], ∃ e u : K → K, Mixed s t (nodes s^3*nodes t) R J e u) := by
  have hs := h.three a
  obtain ⟨L,M,c,hf,hm⟩ := h.model
  have hl := mul_left_cancel₀ (pow_ne_zero 3 (nodes_monic _).ne_zero) (hf.symm.trans h.shape)
  rw [hl,hs] at hm
  have hd := hm.dl
  rw [nodes_degree] at hd
  refine ⟨hs,by omega,h.split_roots.2.symm,⟨M,c,hm⟩,?_⟩
  rw [← h.shape]
  exact h.mixed a

end J2.ThreeEightyFour.Twelve

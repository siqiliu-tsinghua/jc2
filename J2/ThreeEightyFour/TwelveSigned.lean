module

public import J2.ThreeEightyFour.TwelvePositions

/-! # Regrouping eighteen simple sites into three monic polynomials -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow ClockReduction Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A B D M R T : K[X]} {c d r : K}


open scoped Classical

def balance (A L M : K[X]) : K[X] :=
  7*derivative A*L*M+A*derivative L*M-2*A*L*derivative M

structure Cubics (A L M : K[X]) (c : K) : Prop where
  am : A.Monic
  lm : L.Monic
  mm : M.Monic
  da : A.natDegree = 3
  dl : L.natDegree = 3
  dm : M.natDegree = 12
  cn : c ≠ 0
  eqn : balance A L M = C c

variable {F : Type*} [Field F] {s t : Finset K} {y : K → F} {k : F}

omit [CharZero K] [IsAlgClosed K] in
theorem mass_constant (y : K → F) (w : F)
    (hw : ∀ z ∈ t, (mass f z : F) = w) :
    ClockReduction.numerator t y (mass f) = C w*derivative (sites t y) := by
  unfold ClockReduction.numerator sites
  rw [derivative_prod_finset,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [hw i hi,derivative_X_sub_C,mul_one]

omit [CharZero K] [IsAlgClosed K] in
theorem Column.regroup (h : Column P Q f J) (hs : f.roots.toFinset ⊆ s)
    (hn : ClockReduction.numerator s y (mass f) = C k) :
    balance (sites (group f 3) y) (sites (group f 1) y)
      (sites (s \ f.roots.toFinset) y) = C k := by
  have he : Disjoint (group f 3) (group f 1) := h.split_roots.2.symm
  have hf : f.roots.toFinset = group f 3 ∪ group f 1 :=
    h.split_roots.1.trans (Finset.union_comm _ _)
  have hd : Disjoint f.roots.toFinset (s \ f.roots.toFinset) := Finset.disjoint_sdiff
  have h₁ := mass_constant (f := f) (t := group f 1) y 1 (by
    intro z hz
    rw [mass,(mem_group (by decide : 0 < 1)).mp hz]
    norm_num)
  have h₃ := mass_constant (f := f) (t := group f 3) y 7 (by
    intro z hz
    rw [mass,(mem_group (by decide : 0 < 3)).mp hz]
    norm_num)
  have h₀ := mass_constant (f := f) (t := s \ f.roots.toFinset) y (-2) (by
    intro z hz
    have hh := (Finset.mem_sdiff.mp hz).2
    have hzero := Nat.eq_zero_of_not_pos (mt (GD.root_mem h.monic.ne_zero).mpr hh)
    rw [mass,hzero]
    norm_num)
  have hr := numerator_union y (mass f) hd
  rw [Finset.union_sdiff_of_subset hs,hn,h₀] at hr
  have he' : ClockReduction.numerator f.roots.toFinset y (mass f) =
      7*derivative (sites (group f 3) y)*sites (group f 1) y+
      sites (group f 3) y*derivative (sites (group f 1) y) := by
    rw [hf,numerator_union y (mass f) he,h₃,h₁,map_one,one_mul,map_ofNat]
  have hu : sites f.roots.toFinset y = sites (group f 3) y*sites (group f 1) y := by
    rw [hf,sites,Finset.prod_union he]
    rfl
  rw [he',hu,map_neg,map_ofNat] at hr
  rw [hr,balance]
  ring

variable {O : ValuationSubring K} {Y : K → O}

omit [CharZero K] [IsAlgClosed K] in
theorem reduce_sites (Y : K → O) (s : Finset K) :
    RedPoly O (sites s (fun i => O.subtype (Y i))) (sites s (red Y)) :=
  ⟨sites s Y,sites_map _ _ _,sites_map _ _ _⟩

omit [CharZero K] [IsAlgClosed K] in
theorem turn_sites (hs : s.card = 3) (h : ∀ i ∈ s, i = a+d*O.subtype (Y i))
    (hd : d ≠ 0) :
    C (d^3)⁻¹*(nodes s).comp (C a+C d*X) = sites s (fun i => O.subtype (Y i)) := by
  have he := sites_affine s id (fun i => O.subtype (Y i)) a d h
  change C (d^3)⁻¹*(sites s id).comp (C a+C d*X) = _
  rw [he,hs,← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hd),map_one,one_mul]

theorem Column.reduce31 (h : Column P Q f J) (ha : Attached P Q) :
    ∃ O : ValuationSubring K, CharP (ResidueField O) 31 ∧
    ∃ A L M B R : (ResidueField O)[X], ∃ c v : ResidueField O,
      Cubics A L M c ∧ Relations A L B R v := by
  obtain ⟨O,hO⟩ := over_prime K (by decide : Nat.Prime 31)
  obtain ⟨s,Y,b,d,k,hs,hf,hd,he,hk,hn⟩ := h.positions ha O
  obtain ⟨h₃,h₁,hdis,_,R,e,u,g⟩ := h.six_sites ha
  have hw := (g.direction h₃ h₁).relations (by rw [nodes_degree,h₁])
  have ht : (C b+C d*X).natDegree = 1 := by
    rw [add_comm,natDegree_add_C,natDegree_C_mul hd,natDegree_X]
  have hv := hw.change (d^3)⁻¹ ht
    (show derivative (C b+C d*X) = C d by simp [derivative_mul])
  rw [turn_sites h₃ (fun i hi => he i (hf (Finset.filter_subset _ _ hi))) hd,
    turn_sites h₁ (fun i hi => he i (hf (Finset.filter_subset _ _ hi))) hd] at hv
  obtain ⟨B₀,R₀,v,hv₀⟩ := hv.transfer (sites_monic _ _) (sites_monic _ _)
    (reduce_sites Y _) (reduce_sites Y _) (by rw [sites_degree,h₁])
  refine ⟨O,hO,_,_,_,B₀,R₀,k,v,⟨sites_monic _ _,sites_monic _ _,sites_monic _ _,
    by rw [sites_degree,h₃],by rw [sites_degree,h₁],?_,hk,h.regroup hf hn⟩,hv₀⟩
  rw [sites_degree,Finset.card_sdiff_of_subset hf,h.split_roots.1,
    Finset.card_union_of_disjoint hdis.symm,hs,h₃,h₁]

end J2.ThreeEightyFour.Twelve

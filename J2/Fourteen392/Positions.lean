module

public import J2.Fourteen392.Chord

/-! # 双四重根的近组位置方程 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

def pairedForm (L D : K[X]) :=
  18*(2*X-1)*L*D+3*(X*(X-1))*derivative L*D-2*(X*(X-1))*L*derivative D

structure Positions (n m : ℕ) (L : K[X]) : Prop where
  monic : L.Monic
  degree : L.natDegree = n
  first : L.eval 0 ≠ 0
  second : L.eval 1 ≠ 0
  base : ∃ D κ, D.Monic ∧ D.natDegree = m ∧ κ ≠ 0 ∧ pairedForm L D = C κ

theorem pairedForm_eq {ι : Type*} [Zero ι] [One ι] {w : ι → ℤ} {V M : Finset ι}
    {Y : ι → K} {κ : K} (h₀ : Y 0 = 0) (h₁ : Y 1 = 1)
    (hw : w 0 = 18) (hw' : w 1 = 18) (hv : ∀ i ∈ V, w i = 3) (hm : ∀ i ∈ M, w i = -2)
    (hz : 0 ∉ insert 1 (V ∪ M)) (ho : 1 ∉ V ∪ M) (hd : Disjoint V M)
    (he : numerator (insert 0 (insert 1 (V ∪ M))) Y w = C κ) :
    pairedForm (sites V Y) (sites M Y) = C κ := by
  rw [numerator_insert Y w hz,sites_insert Y ho,numerator_insert Y w ho,
    hw,hw',h₀,h₁,numerator_union Y w hd,numerator_same Y 3 hv,numerator_same Y (-2) hm,
    show sites (V ∪ M) Y = sites V Y * sites M Y from Finset.prod_union hd] at he
  rw [← he,pairedForm]
  norm_num [map_ofNat]
  ring

set_option maxHeartbeats 600000 in
theorem Paired29.positions (h : Paired29 f u S T x y t a d c) {m n : ℕ}
    (ht : T.card = 2+n+m) (hv : (u ∩ T).card = n) :
    Positions n m (sites (u ∩ T) (coord y)) := by
  let V := u ∩ T
  let M := T \ insert 0 (insert 1 V)
  have h₀ : 0 ∉ V := fun hh => h.light.nz (Finset.mem_inter.mp hh).1
  have h₁ : 1 ∉ V := fun hh => h.light.na (Finset.mem_inter.mp hh).1
  have hs : insert 0 (insert 1 V) ⊆ T :=
    Finset.insert_subset h.zero (Finset.insert_subset h.one Finset.inter_subset_right)
  have hm : M.card = m := by
    rw [show M = T \ insert 0 (insert 1 V) by rfl,Finset.card_sdiff_of_subset hs,
      Finset.card_insert_of_notMem (by simp [h₀]),Finset.card_insert_of_notMem h₁,ht,hv]
    omega
  have hh (i) (hi : i ∈ M) : i ∉ insert 0 (insert 1 V) := (Finset.mem_sdiff.mp hi).2
  have hz : 0 ∉ insert 1 (V ∪ M) := by
    have hx : 0 ∉ M := fun hi => hh 0 hi (Finset.mem_insert_self ..)
    simp [h₀,hx]
  have ho : 1 ∉ V ∪ M := fun hi => (Finset.mem_union.mp hi).elim h₁
    (fun h => hh _ h (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
  have hd : Disjoint V M := Finset.disjoint_left.mpr fun i hi hj =>
    hh _ hj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))
  have hT : insert 0 (insert 1 (V ∪ M)) = T := by
    rw [← Finset.insert_union,← Finset.insert_union,Finset.union_sdiff_of_subset hs]
  have hu (i) (hi : i ∈ V) : weight f i = 3 := by
    rw [weight,h.light.order _ (Finset.mem_inter.mp hi).1]; decide
  have hw (i) (hi : i ∈ M) : weight f i = -2 := by
    have he : i ∉ f.roots.toFinset := by
      rw [h.light.roots]
      intro hj
      apply hh i hi
      simp only [Finset.mem_insert] at hj ⊢
      exact hj.imp_right fun hl => hl.imp_right fun hr => Finset.mem_inter.mpr
        ⟨hr,(Finset.mem_sdiff.mp hi).1⟩
    rw [GD.root_mem h.nonzero] at he
    rw [weight,Nat.eq_zero_of_not_pos he]; decide
  obtain ⟨κ,hne,hκ⟩ := h.close.signed
  let q := red y 1-red y 0
  have hq : q ≠ 0 := h.den
  have he := numerator_affine T (red y) (coord y) (weight f) (red y 0) q
    (fun i _ => by rw [coord,position,mul_div_cancel₀ _ hq,add_sub_cancel])
  rw [hκ.numerator_eq h.close.distinct (by omega),C_comp,← hT] at he
  let D := sites M (coord y)
  let N := (insert 0 (insert 1 (V ∪ M))).card-1
  refine ⟨sites_monic ..,(sites_degree ..).trans hv,sites_unit (fun _ hi => h.nz hi),
    sites_unit (fun _ hi => h.na hi),D,κ/q^N,sites_monic ..,(sites_degree ..).trans hm,
    div_ne_zero hne (pow_ne_zero _ hq),?_⟩
  apply pairedForm_eq (show coord y 0 = 0 by simp [coord,position]) h.high
    (show weight f 0 = 18 by rw [weight,h.light.atZero]; decide)
    (show weight f 1 = 18 by rw [weight,h.light.atOther]; decide) hu hw hz ho hd
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero N hq))
  rw [← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ hq)]
  exact he.symm

theorem Twelve.paired [CharZero K] [IsAlgClosed K] {P Q : Plane K} {J : K}
    (h : Twelve P Q f J) (O : ValuationSubring K) [CharP (ResidueField O) 29] :
    ∃ (V : Finset K) (Y R : K → ResidueField O) (j : ResidueField O),
      Chord V Y R j ∧ ((V.card = 1 ∧ Positions 1 5 (sites V Y)) ∨
        (V.card = 3 ∧ Positions 3 8 (sites V Y))) := by
  obtain ⟨P,Q,F,J',u,ht⟩ := h.twin
  obtain ⟨S,T,x,y,t,a,d,c,hg⟩ := ht.group O
  obtain ⟨Q',c',hn⟩ := ht.normal
  obtain ⟨U,V,B,v,hd⟩ := hn.duet
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := hd.prepare hn.nz hn.jn
  obtain ⟨R,j,hc⟩ := hg.chord hp
  refine ⟨_,_,R,j,hc,?_⟩
  rcases hg.shape with ⟨hw,hm⟩|⟨hw,hm⟩
  · exact Or.inl ⟨hm,hg.positions hw hm⟩
  exact Or.inr ⟨hm,hg.positions hw hm⟩

end J2.Fourteen392

module

public import J2.Seven348.Triple.Spread
public import J2.Good.Polynomial

/-! # A monic degree-twelve auxiliary polynomial over the valuation ring -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open IsLocalRing ClockReduction Good

variable {K : Type*} [Field K] {A : ValuationSubring K}
    {f T M G U B : K[X]} {r c : K}

theorem lift_roots [IsAlgClosed K] (hm : T.Monic)
    (hi : ∀ z, T.IsRoot z → z ∈ A) :
    ∃ U : Polynomial A, U.Monic ∧ U.natDegree = T.natDegree ∧ U.map A.subtype = T := by
  let s := T.roots.toFinset
  choose! x hx using fun z (hz : z ∈ s) =>
    (show ∃ a : A, A.subtype a = z from
      ⟨⟨z,hi z ((mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hz))⟩,rfl⟩)
  let U := ∏ z ∈ s, (X-C (x z))^T.rootMultiplicity z
  have hU : U.Monic := monic_prod_of_monic _ _ (fun z _ => (monic_X_sub_C _).pow _)
  have hT : U.map A.subtype = T := by
    have e := (IsAlgClosed.splits T).eq_prod_roots_of_monic hm
    rw [Finset.prod_multiset_map_count] at e
    simp only [count_roots] at e
    unfold U
    rw [Polynomial.map_prod]
    exact (Finset.prod_congr rfl
      (fun i hi => by rw [Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,hx _ hi])).trans e.symm
  exact ⟨U,hU,(hU.natDegree_map A.subtype).symm.trans (congrArg natDegree hT),hT⟩

structure ClockData {T₀ : Type*} [CommRing T₀] (T M G : Polynomial T₀) (c : T₀) : Prop where
  monic : T.Monic
  mother : M.Monic
  aux : G.Monic
  degree : T.natDegree = 3
  size : M.natDegree = 3
  width : G.natDegree = 12
  eqn : 17*derivative T*M*G-T*derivative M*G-4*T*M*derivative G = C c

theorem clock_data (ht : T.Monic) (hm : M.Monic) (hd : T.natDegree = 3)
    (hm' : M.natDegree = 3) (hg : G.natDegree = 12)
    (he : 17*derivative T*M*G-T*derivative M*G-4*T*M*derivative G = 1) :
    ∃ (H : K[X]) (c : K), c ≠ 0 ∧ ClockData T M H c := by
  have hn := ne_zero_of_natDegree_gt (by rw [hg]; decide : 0 < G.natDegree)
  refine ⟨GD.unitLeading G,_,inv_ne_zero (leadingCoeff_ne_zero.mpr hn),ht,hm,
    GD.unit_monic hn,hd,hm',(GD.unit_degree hn).trans hg,?_⟩
  rw [GD.unitLeading,derivative_mul,derivative_C]
  linear_combination C G.leadingCoeff⁻¹*he

variable [CharZero K] [IsAlgClosed K]

theorem clock_integral (A : ValuationSubring K) [CharP (ResidueField A) 17]
    (d : ClockData T M G c) (hn : c ≠ 0) (hf : f = T^7*M)
    (h₀ : f.rootMultiplicity 0 = 7) (h₁ : f.rootMultiplicity 1 = 7) :
    ∃ (U V W : Polynomial A) (a : A), IsUnit a ∧ U.map A.subtype = T ∧
      V.map A.subtype = M ∧ W.map A.subtype = G ∧ 17*A.subtype a = c ∧
      (∀ z, T.eval z = 0 → z ∈ A) ∧ ClockData U V W (17*a) := by
  have hm : f.Monic := by rw [hf]; exact (d.monic.pow _).mul d.mother
  have hS : (T*M*G).Monic := (d.monic.mul d.mother).mul d.aux
  have hh : Clock 3 4 f (T*M*G) c := by
    refine ⟨by decide,by decide,hm.ne_zero,hn,?_⟩
    rw [hf,derivative_mul,derivative_pow,derivative_mul,derivative_mul]
    norm_num [map_ofNat]
    linear_combination T^7*M*d.eqn
  obtain ⟨hc,hw,_,hr⟩ := clock_roots hh hm hS
  rw [natDegree_mul (d.monic.mul d.mother).ne_zero d.aux.ne_zero,
    natDegree_mul d.monic.ne_zero d.mother.ne_zero,d.degree,d.size,d.width] at hc
  have hd : 3*f.natDegree = 4*18 := by
    rw [hf,natDegree_mul (d.monic.pow _).ne_zero d.mother.ne_zero,natDegree_pow,d.degree,d.size]
  obtain ⟨hi,a,ha,he⟩ := integral A hr hc
    (hh.support ((GD.root_mem hm.ne_zero).mpr (by rw [h₀]; decide)))
    (hh.support ((GD.root_mem hm.ne_zero).mpr (by rw [h₁]; decide))) (by rw [h₀]; decide)
    (weight_bound hd hc hw) hn
  have hu (z : K) (hz : (T*M*G).IsRoot z) : z ∈ A :=
    hi z (Multiset.mem_toFinset.mpr ((mem_roots hS.ne_zero).mpr hz))
  obtain ⟨U,hU,du,u⟩ := lift_roots (A := A) d.monic
    (fun z hz => hu z (by simp [Polynomial.IsRoot,hz.eq_zero]))
  obtain ⟨V,hV,dv,v⟩ := lift_roots (A := A) d.mother
    (fun z hz => hu z (by simp [Polynomial.IsRoot,hz.eq_zero]))
  obtain ⟨W,hW,dw,w⟩ := lift_roots (A := A) d.aux
    (fun z hz => hu z (by simp [Polynomial.IsRoot,hz.eq_zero]))
  refine ⟨U,V,W,a,ha,u,v,w,he.symm,(fun z hz => hu z (by simp [Polynomial.IsRoot,hz])),
    hU,hV,hW,du.trans d.degree,dv.trans d.size,dw.trans d.width,?_⟩
  apply Polynomial.map_injective A.subtype A.subtype_injective
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_ofNat,← derivative_map,
    u,v,w,map_C,map_mul,map_ofNat,he,d.eqn]

end J2.Seven348.Triple

module

public import J2.Fourteen392.PairedFar

/-! # 归一化的单根位置与位置多项式 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

def coord (y : K → O) := position y (red y 1-red y 0)

def unitPart (L : K[X]) := C (L.eval 0)⁻¹*L

theorem unit_factors {ι : Type*} {V : Finset ι} {Y : ι → K}
    (hn : ∀ i ∈ V, Y i ≠ 0) :
    unitPart (sites V Y) = factors V (fun i => (Y i)⁻¹) := by
  rw [unitPart,sites,eval_prod,← Finset.prod_inv_distrib,map_prod,
    ← Finset.prod_mul_distrib,factors]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [eval_sub,eval_X,eval_C,zero_sub,inv_neg,map_neg,mul_sub,neg_mul,neg_mul,
    ← map_mul,inv_mul_cancel₀ (hn i hi),map_one]
  ring

theorem Paired29.den (h : Paired29 f u S T x y t a d c) :
    red y 1-red y 0 ≠ 0 := by
    have := h.gap_unit
    rw [map_sub] at this
    exact this

theorem Paired29.high (h : Paired29 f u S T x y t a d c) :
    coord y 1 = 1 := div_self h.den

theorem Paired29.inj (h : Paired29 f u S T x y t a d c) :
    Set.InjOn (coord y) T := by
  intro i hi j hj he
  exact h.close.distinct hi hj (sub_left_inj.mp ((div_left_inj' h.den).mp he))

theorem Paired29.nz (h : Paired29 f u S T x y t a d c) (hi : i ∈ u ∩ T) :
    coord y i ≠ 0 := by
  have he : coord y 0 = 0 := by simp [coord,position]
  exact fun hw => h.light.nz ((h.inj (Finset.mem_inter.mp hi).2 h.zero (hw.trans he.symm) :
    i = 0) ▸ (Finset.mem_inter.mp hi).1)

theorem Paired29.na (h : Paired29 f u S T x y t a d c) (hi : i ∈ u ∩ T) :
    coord y i ≠ 1 := fun hw => h.light.na ((h.inj (Finset.mem_inter.mp hi).2 h.one
      (hw.trans h.high.symm) : i = 1) ▸ (Finset.mem_inter.mp hi).1)

theorem Paired29.local (h : Paired29 f u S T x y t a d c) (hi : i ∈ T) :
    Red O i (coord y i) := by
  have hr := quotient_red (y i-y 0) _ h.gap_unit
  rw [map_sub (residue O),map_sub (residue O)] at hr
  have he : i = O.subtype (y i-y 0)/O.subtype (y 1-y 0) := by
    rw [← mul_div_mul_left _ _ (mul_ne_zero h.width (subtype_ne h.close.ne)),
      ← h.single hi,← h.single h.one,div_one]
  rw [← he] at hr
  exact hr

theorem Paired29.inverse (h : Paired29 f u S T x y t a d c) (hi : i ∈ u) :
    Red O i⁻¹ (if i ∈ T then (coord y i)⁻¹ else 0) := by
  split
  · rename_i ht
    exact (h.local ht).inv (h.nz (Finset.mem_inter.mpr ⟨hi,ht⟩))
  rename_i ht
  obtain ⟨v,hv⟩ := h.outside hi ht h.zero
  have hd : Red O (O.subtype d) 0 := ⟨_,rfl,h.close.small⟩
  simpa only [zero_mul,sub_zero,mul_inv_cancel_left₀ (subtype_ne h.close.ne)] using hd.mul hv

theorem Paired29.polynomial (h : Paired29 f u S T x y t a d c) :
    RedPoly O (unitPart (sites u id)) (unitPart (sites (u ∩ T) (coord y))) := by
  have hz : ∀ i ∈ u, id i ≠ 0 := fun i hi he => h.light.nz ((show i = 0 from he) ▸ hi)
  rw [unit_factors hz,unit_factors (fun i hi => h.nz hi)]
  have hb := reduce_factors (fun i hi => h.inverse (i := i) hi : ∀ i ∈ u, _)
  unfold factors at hb ⊢
  rw [← Finset.prod_ite_mem]
  convert hb using 1
  · rfl
  exact Finset.prod_congr rfl fun i _ => by by_cases ht : i ∈ T <;> simp [ht]

theorem sites_unit {ι : Type*} {V : Finset ι} {Y : ι → K} {v : K}
    (hn : ∀ i ∈ V, Y i ≠ v) : (sites V Y).eval v ≠ 0 := by
  simp only [sites,eval_prod,Finset.prod_ne_zero_iff,eval_sub,eval_X,eval_C]
  exact fun i hi => sub_ne_zero.mpr (hn i hi).symm

end J2.Fourteen392

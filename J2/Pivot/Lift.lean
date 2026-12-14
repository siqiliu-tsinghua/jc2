module

public import J2.Pivot.Primitive

/-! # Specialization and symmetry of the product of root distances on one disc -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L]
namespace Point
variable {h : Point K L} {P Q : Polynomial h.O} {F G : Polynomial L} {f g : Polynomial K}
    {s t : Multiset L} {a b : K} {u v : L}

/-- A polynomial over the valued extension specializing to a specified polynomial
over the constant field. The two degrees may be different. -/
def Lift (h : Point K L) (F : Polynomial L) (f : Polynomial K) :=
  ∃ P : Polynomial h.O, P.map h.O.subtype = F ∧ P.map h.ρ = f.map h.κ

theorem Lift.nz (hp : h.Lift F f) (hf : f ≠ 0) : F ≠ 0 := by
  obtain ⟨P,rfl,hP⟩ := hp
  apply (Polynomial.map_ne_zero_iff h.O.subtype_injective).mpr
  intro hz
  exact (Polynomial.map_ne_zero_iff h.κ.injective).mpr hf (by rw [← hP,hz,Polynomial.map_zero])

theorem Lift.deriv (hp : h.Lift F f) : h.Lift (derivative F) (derivative f) := by
  obtain ⟨P,rfl,hP⟩ := hp
  exact ⟨derivative P,by rw [derivative_map],by rw [← derivative_map,hP,derivative_map]⟩

theorem Lift.eval (hp : h.Lift F f) (hu : h.Close a u) (hne : f.eval a ≠ 0) :
    h.ν (F.eval u) = 1 := by
  obtain ⟨P,rfl,hP⟩ := hp
  let w : h.O := ⟨u,hu.integral⟩
  have hm : h.ρ (P.eval w) ≠ 0 := by
    rw [← eval_map_apply,hP,(h.close_iff a w).mp hu,eval_map_apply]
    exact (_root_.map_ne_zero h.κ).mpr hne
  rw [show u = h.O.subtype w from rfl,eval_map_apply]
  exact h.val _ hm

theorem Lift.le (hp : h.Lift F f) (hu : h.ν u ≤ 1) : h.ν (F.eval u) ≤ 1 := by
  obtain ⟨P,rfl,_⟩ := hp
  let w : h.O := ⟨u,(h.O.valuation_le_one_iff _).mp hu⟩
  rw [show u = h.O.subtype w from rfl,eval_map_apply]
  exact (h.O.valuation_le_one_iff _).mpr (P.eval w).prop

variable [IsAlgClosed L]

theorem Lift.count (hp : h.Lift F f) (hf : f ≠ 0) (a : K) :
    (h.block a F.roots).card = f.rootMultiplicity a := by
  obtain ⟨P,rfl,hP⟩ := hp
  have hn : P.map h.ρ ≠ 0 := hP.trans_ne ((Polynomial.map_ne_zero_iff h.κ.injective).mpr hf)
  rw [(reads hn).count,hP,← eq_rootMultiplicity_map h.κ.injective]

theorem Lift.value (hp : h.Lift F f) (hf : f ≠ 0) (hu : h.Close a u) :
    h.ν (F.eval u) = ((h.block a F.roots).map fun z => h.ν (u-z)).prod := by
  obtain ⟨P,rfl,hP⟩ := hp
  have hn : P.map h.ρ ≠ 0 := hP.trans_ne ((Polynomial.map_ne_zero_iff h.κ.injective).mpr hf)
  exact (reads hn).value _ _ hu

def weight (h : Point K L) (s : Multiset L) (F : Polynomial L) :=
  (s.map fun z => h.ν (F.eval z)).prod

theorem weight_swap (hp : h.Lift F f) (hq : h.Lift G g) (hf : f ≠ 0) (hg : g ≠ 0) (a : K) :
    h.weight (h.block a F.roots) G = h.weight (h.block a G.roots) F := by
  rw [weight,weight]
  conv_lhs =>
    rw [Multiset.map_congr rfl
      (g := fun z => ((h.block a G.roots).map fun w => h.ν (z-w)).prod)
      (fun z hz => hq.value hg (mem_block.mp hz).2)]
  rw [Multiset.prod_map_prod_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro w hw
  rw [hp.value hf (mem_block.mp hw).2]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => h.ν.map_sub_swap z w)

end Point

end J2.Pivot

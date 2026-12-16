module

public import J2.SixPair.Single
public import J2.Pivot.Light

/-! # Orders of critical products at the two sixfold and two light roots -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Pivot Poles Residue

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}

variable [CharZero K] [IsAlgClosed K]

variable {L : Type*} [Field L] [IsAlgClosed L]

omit [CharZero K] in
theorem Frame.lights (g : Frame γ P Q R f J) (h₁ : f.rootMultiplicity 1 = 6) :
    ∃ S : Finset K, S.card = 2 ∧ 0 ∉ S ∧ 1 ∉ S ∧ ∀ t ∈ S, f.rootMultiplicity t = 1 := by
  classical
  let s := f.roots.toFinset
  let S := (s.erase 0).erase 1
  have hz : (0:K) ∈ s := (GD.root_mem g.monic.ne_zero).mpr (by rw [g.zero]; decide)
  have ho : (1:K) ∈ s.erase 0 := Finset.mem_erase.mpr
    ⟨one_ne_zero,(GD.root_mem g.monic.ne_zero).mpr (by rw [h₁]; decide)⟩
  have hl : ∀ t ∈ S, f.rootMultiplicity t = 1 := by
    intro t ht
    obtain ⟨hu,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨hv,ht⟩ := Finset.mem_erase.mp ht
    have := (GD.root_mem g.monic.ne_zero).mp ht
    exact le_antisymm (g.other _ hv hu) this
  refine ⟨S,?_,by simp [S],by simp [S],hl⟩
  have ht := Point.count_all f
  have hs : s = insert 0 (insert 1 S) := by
    rw [show insert 1 S = s.erase 0 from Finset.insert_erase ho,Finset.insert_erase hz]
  change ∑ z ∈ s, f.rootMultiplicity z = _ at ht
  rw [hs,Finset.sum_insert (by simp [S]),Finset.sum_insert (by simp [S]),g.zero,h₁,
    Finset.sum_congr rfl hl,g.degree] at ht
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at ht
  omega

namespace Frame

variable (g : Frame γ P Q R f J) (h : Point K L)
include g

omit [CharZero K] [IsAlgClosed K] in
theorem order (z : K) : (border P).rootMultiplicity z = 2*f.rootMultiplicity z := by
  rw [g.first,order_pow g.monic.ne_zero]

theorem light (hz : f.rootMultiplicity z = 1) :
    h.AtMost 14 (h.single 1 P Q z) := by
  have ht : (border P).rootMultiplicity z = 2 := by rw [g.order,hz]
  exact h.light ht (by decide) (E := 14) (F := 21) (c := 6) (a := 7) (j := 14)
    rfl rfl rfl g.equation g.jn (by decide +kernel)

theorem heavy (hz : f.rootMultiplicity z = 6) :
    h.AtMost 187 (h.single 1 P Q z) := by
  have ht : (border P).rootMultiplicity z = 12 := by rw [g.order,hz]
  have t := g.tie hz
  have hu := move_source (a := 1) (b := 1) (m := 12) (n := 18)
    t.first t.second g.equation (E' := 2) (D' := 3) (j := 0) rfl rfl rfl
  have hs := h.separate_local (by decide : 0 < 1) hu (by simpa using g.jn)
  exact h.terminal (i := 1) (a := 1) (b := 1) (m := 12) (n := 18) (j := 17)
    (by decide) (by decide) (by decide) t.first t.second ht (by decide) rfl rfl hs

set_option maxRecDepth 4096 in
theorem positive (h₁ : f.rootMultiplicity 1 = 6) :
    h.AtMost 489 (h.cross (h.e^1) P Q) := by
  classical
  obtain ⟨S,hS,hz,ho,hl⟩ := g.lights h₁
  have hd : (border P).natDegree = 28 := by rw [g.first,natDegree_pow,g.degree]
  have hb := base_nz hd (by decide)
  have hu : MonicY P 28 := g.table.monic
  rw [← h.total_cross (by decide : 0 < 1) hb
    ((h.top (m := 27) hu _).1.trans (base_degree hd).symm)]
  let M : K → ℕ := fun z => if z ∈ S then 14 else 187
  have hw (z : K) (ht : 0 < f.rootMultiplicity z) :
      (Point.base P).rootMultiplicity z = 2*f.rootMultiplicity z-1 :=
    base_order (g.order z) (by omega)
  have hz' : (Point.base P).rootMultiplicity 0 = 11 := by
    rw [hw _ (by rw [g.zero]; decide),g.zero]
  have ho' : (Point.base P).rootMultiplicity 1 = 11 := by
    rw [hw _ (by rw [h₁]; decide),h₁]
  have hl' (z : K) (hs : z ∈ S) : (Point.base P).rootMultiplicity z = 1 := by
    rw [hw _ (by rw [hl _ hs]; decide),hl _ hs]
  have he := h.estimate (by decide : 0 < 1) hb (h.separate_local (by decide) g.equation g.jn)
    (insert 0 (insert 1 S)) M (by
      intro z ht
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl|rfl|ht
      · rw [hz']; decide
      · rw [ho']; decide
      rw [hl' _ ht]; decide) (by
      intro z ht
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl|rfl|ht
      · simpa [Point.AtMost,M,hz] using g.heavy h g.zero
      · simpa [Point.AtMost,M,ho] using g.heavy h h₁
      simpa [Point.AtMost,M,ht] using g.light h (hl _ ht))
  have hm : ∑ z ∈ S, M z = 2*14 := by
    rw [Finset.sum_congr rfl (show ∀ z ∈ S, M z = 14 from fun z hs => ite_eq_left hs),
      Finset.sum_const,smul_eq_mul,hS]
  have ht : (∑ z ∈ S, (Point.base P).rootMultiplicity z) = 2 := by
    rw [Finset.sum_congr rfl hl',Finset.sum_const,smul_eq_mul,hS]
  simp only [Finset.sum_insert (show (0:K) ∉ insert 1 S by simp [hz]),
    Finset.sum_insert ho,hm,ht,hz',ho',base_degree hd,show M 0 = 187 from ite_eq_right hz,
    show M 1 = 187 from ite_eq_right ho] at he
  rw [Point.AtMost]
  exact he

end Frame

end J2.SixPair

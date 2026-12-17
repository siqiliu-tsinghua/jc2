module

public import J2.ThreeFortyNine.FifteenBounds
public import J2.Fifteen37.End
public import J2.Poles.Along

/-! # The fifteenfold terminal pole of slope 3/2 in degree 345 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyNine
open Polynomial Residue Poles Fifteen37

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {F : K[X]} {z J : K}

namespace Fifteen

theorem Input.exclude (h : Input P Q R F z J) : False := by
  have hc := h.toData.at_zero h.root (by decide)
  obtain ⟨U,V,path,g,t⟩ := hc.forced (a := 3) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨S,hs⟩ := h.toData.along path (by decide)
  have w : Input U V S F z J := ⟨hs,h.ne,h.root,h.other,h.light⟩
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.root] at hG
  have path₀ : Shifts 2 3 4 15 (center 0 P) (center 0 Q) U V := by
    simpa [center] using path
  have hh := t.endForm g path₀ h.first h.second (h.toData.centered 0) hG
    (d := 1) rfl (by decide) rfl
  obtain ⟨f,u,ht⟩ := hh.compress (q := 37) (by norm_num [h.jn])
    (by decide) (by decide) (by decide) rfl
  obtain ⟨W,hW⟩ := Good.quotient_jet ht.small.base 12 u
  refine w.impossible (μ := signal (G.eval 0) W) ?_ ?_
  · rw [scaled]
    exact mul_ne_zero (pow_ne_zero _ ht.unit) (rows ht hW (Or.inl rfl))
  intro j i v hj hi hv
  obtain ⟨hy,he⟩ := MomentOrder.y_lead K 3 2 j
  obtain ⟨hb,hd⟩ := hy.initial_mul t.second
  split
  · obtain ⟨D,hD,hv',hd'⟩ := hv.leading (by decide) t.ap t.bp t.first hb
      (by omega) (by omega) hh.da
    rw [hd,he] at hd'
    refine Fifteen37.read ht hW (by omega) (i := 8+j/2) (by omega) ⟨D,?_,?_,hd'⟩
    · rw [hh.da]
      by_cases hz : D = 0
      · simp [hz]
      exact (natDegree_lt_iff_degree_lt hz).mpr hD
    rw [leadingCoeff,hh.da]
    exact hv'
  exact hv.early (by decide) t.ap t.bp t.first hb (by omega) (by omega)

end Fifteen

theorem fifteen (g : Routed P Q H z 2 3 92 23 92 23 5 1 23 4 15 ⟨92,23,[]⟩) : False := by
  have b := g.toBranch
  obtain ⟨hz,hl⟩ := b.single_orbit (l := 5) (by decide) (by decide +kernel)
  obtain ⟨U,V,R,a,h,_,_⟩ := Cover.full b (γ := 6) rfl rfl
  let F := GD.unitLeading (col H)
  have ho (t : K) : (F.comp (X+C (z^5))).rootMultiplicity t = F.rootMultiplicity (t+z^5) := by
    rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  apply Fifteen.Input.exclude ⟨h.translate (z^5),neg_ne_zero.mpr (pow_ne_zero 5 b.root_ne),?_,?_,?_⟩
  · rw [ho,zero_add,hz]
  · rw [ho,neg_add_cancel]
    obtain ⟨h₁,h₂⟩ := Cover.positive_zero b
    exact ⟨h₁,by unfold F; omega⟩
  intro t ht ht'
  have hn : t+z^5 ≠ 0 := by simpa [eq_neg_iff_add_eq_zero] using ht'
  obtain ⟨L,κ,hp,hq⟩ := b.positions
  have hm := b.corners hp hq
  have h' := b.column_positions hp
  have h₁ := hl (t+z^5) (by simpa using ht)
  rw [ho,h'.order hn,pow_one]
  rw [h'.order hn,pow_one] at h₁
  by_contra! hu
  have hh := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem h'.ne).mpr (by omega :
    0 < L.rootMultiplicity (t+z^5)),rfl⟩
  rw [show (Sieve.Edge.mk 92 23 5 1 23 4 15).corners 2 3 =
    [(2,[15,2,1]),(2,[15,3])] by decide +kernel] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨_,he⟩ | ⟨_,he⟩ <;> rw [he] at hh <;> simp at hh <;> omega

end J2.ThreeFortyNine

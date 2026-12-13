module

public import J2.OneFortyFour.Column
public import J2.Poles.Five

/-! # The fivefold zero is the unique contributor to the critical row -/

@[expose] public section
noncomputable section
namespace J2.OneFortyFour
open Residue Polynomial

variable {K : Type*} [Field K] {P Q R H B W : Plane K} {J : K}

def initialPlane (P : Plane K) (a b k : ℕ) :=
  reindex (inward a b) (-((a:ℤ)*k)) 1 P

theorem cut : Cut 2 3 12 3 9 5 4 3 7 := by constructor <;> decide

structure Fractional (P Q H : Plane K) : Prop where
  tie : Tie P Q 2 3 9 5 4
  split : Split P Q H 2 3 9 5 4
  root : (col H).rootMultiplicity 0 = 5

namespace Fractional
variable (h : Fractional P Q H)
include h

theorem known : ∃ a : K, a ≠ 0 ∧
    initialCol P 5 4 18 = C a*(GD.unitLeading (col H))^2 := by
  obtain ⟨u,v,hu,_,he,_⟩ := h.split.powers
  have hc := leadingCoeff_ne_zero.mpr (h.split.col_ne h.tie.bp)
  refine ⟨u*(col H).leadingCoeff^2,mul_ne_zero hu (pow_ne_zero _ hc),?_⟩
  have ht : Bound (inward (5:ℕ) (4:ℕ)) P (-((↑(5:ℕ):ℤ)*↑(18:ℕ))) := h.tie.first
  rw [initialCol,ht.border_reindex]
  change col (front P (2*9) 5 4) = _
  rw [he,map_mul,col_C,map_pow,GD.unitLeading,mul_pow,map_mul,map_pow]
  have hh := congrArg (C : K →+* Polynomial K) (mul_inv_cancel₀ hc)
  rw [map_mul,map_one] at hh
  linear_combination -C u*(col H)^2*(C (col H).leadingCoeff*C ((col H).leadingCoeff⁻¹)+1)*hh

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem chart (g : Chart P Q 2 3 12 3 9) :
    Chart (initialPlane P 5 4 18) (initialPlane Q 5 4 27) 2 3 3 7 5 := by
  have hh := g.child h.tie cut h.split 0 h.root (by decide)
  simpa [centerFace,initialPlane] using hh

theorem force (g : Chart P Q 2 3 12 3 9)
    (hp : Piece (initialPlane P 5 4 18) (initialPlane Q 5 4 27) B W 18 75) :
    entry W 2 17 ≠ 0 := by
  have hn := h.split.col_ne h.tie.bp
  have hd := h.split.degree h.tie.bp
  have hm := GD.unit_monic hn
  have hd' := (GD.unit_degree hn).trans hd
  have ho := (GD.unit_order hn 0).trans h.root
  obtain ⟨a,ha,he⟩ := h.known
  have hb := hp.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd']) ha he
  obtain ⟨f,U,V,v,hf,_,hf₀,_,hw,hu,hv,hs⟩ := hp.at_root hb hm hd' ho
    (by decide) (by decide) (by decide) (by decide : 2 < 75)
  have hn' := Poles.five_nonzero (h.chart g) (v := v) (N := 75)
    (by simpa [center] using hv) (by decide)
  have hz : entry V 2 (2*(9-5)-1) = 0 := by
    by_contra hh
    obtain ⟨z,k,A,D,hk,_,hk',ho',hw',ha',hv'⟩ := hw.local_pole
      (by decide) (by decide : 2 < 75) hh
    rw [hu,order_pow hf.ne_zero] at hk'
    have hz : z ≠ 0 := by
      intro hz
      rw [hz,rootMultiplicity_eq_zero (show ¬f.IsRoot 0 from hf₀)] at hk'
      omega
    change (initialCol P 5 4 18).rootMultiplicity z = k at ho'
    rw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hm.ne_zero)),
      rootMultiplicity_C,order_pow hm.ne_zero,GD.unit_order hn] at ho'
    have hl := (h.split.column_gaps h.tie.coprime).mass hn hz
    rw [h.root,hd] at hl
    have hr : (col H).rootMultiplicity z = 1 := by omega
    have hc := g.child h.tie cut h.split z hr (by decide)
    rw [show k = 2 by omega] at hw' ha' hv'
    exact hv' (Poles.one_zero hc ⟨A,D,hw',ha',rfl⟩ (by decide))
  rw [hz,add_zero] at hs
  exact hs.trans_ne hn'

theorem nonzero_jet {L : Polynomial K} (g : Jet P Q L J) : L.coeff 13 ≠ 0 := by
  intro hh
  obtain ⟨B,V,hw,hb,hv⟩ := g.focus hh
  have ht := hw.zoom (by decide) hb h.tie.ap h.tie.bp h.tie.first
    (by decide : 5*18+(135+75) ≤ 4*75)
  have hq := h.tie.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at ht
  obtain ⟨S,hs,hS⟩ := ht.unpad
  apply h.force (jet_chart g) hs
  rw [← entry_pad S 2 17 135,← hS]
  exact (entry_zoom 5 (by decide : 0 < 4) V 13 17).trans hv

theorem nonzero (g : Stage P Q R J) : entry R 13 23 ≠ 0 := by
  rw [← slice_coeff]
  exact h.nonzero_jet g.jet

end Fractional

theorem critical_nine [CharZero K] [IsAlgClosed K] {L : Polynomial K} (g : Jet P Q L J) :
    L.coeff 13 ≠ 0 := by
  obtain ⟨U,V,path,ho⟩ := Stage.resolve_nine (jet_chart g)
  have g' : Jet U V L J := by
    clear ho
    induction path with
    | refl => exact g
    | push _ t _ _ _ ih => exact ih.shift _ t.ap
  rcases ho with ⟨t,a,α,β,hg⟩|⟨H,t,s,h₅⟩
  · exact hg.nonzero_jet (g'.shift _ (by decide : 0 < 1))
  · exact (show Fractional U V H from ⟨t,s,h₅⟩).nonzero_jet g'

end J2.OneFortyFour

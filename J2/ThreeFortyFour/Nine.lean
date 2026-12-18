module

public import J2.ThreeFortyFour.NineMoments
public import J2.ThreeFortyFour.NineReduction
public import J2.Path.SingleOrbit
public import J2.Path.Apply
public import J2.Cover.Full

/-! # The ninth-order center and six simple roots in degree 340 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {F f g k : K[X]} {z J L u : K}

namespace Nine

theorem Input.singular (h : Input P Q R F J)
    (t : Tie P Q 3 4 9 1 2) (e : End P Q f g u L) (hk : GD.Jet 1 3 31 f k) :
    Singular k.coeff := by
  have ht : Residue.Table P Q R 45 60 6 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  obtain ⟨l,hl,hm⟩ := h.marked.moments t e hk (forward_table hT) rfl
  have hs : Source (invert 6 45 P) (invert 6 60 Q) 255 340 2 :=
    ht.source h.toData.source (by decide) (by decide) (by decide)
  have hb := MomentOrder.ratio_of_source hs
  apply Singular.congr _ hl
  apply of_dets
  · apply vanish e.unit hm (by decide) (i := 26) (by simp [Fin.sum_univ_succ])
    exact Minors.ceiling ht hT (by decide) (k := 96) (by decide) hb (by decide)
      (d := 3) (fun r => by omega) (fun s => by omega)
      (j := 430) (by simp [Fin.sum_univ_succ]) (by decide)
  · apply vanish e.unit hm (by decide) (i := 35) (by simp [Fin.sum_univ_succ])
    exact Minors.ceiling ht hT (by decide) (k := 96) (by decide) hb (by decide)
      (d := 4) (fun r => by omega) (fun s => by omega)
      (j := 565) (by simp [Fin.sum_univ_succ]) (by decide)
  · apply vanish e.unit hm (by decide) (i := 45) (by simp [Fin.sum_univ_succ])
    exact Minors.ceiling ht hT (by decide) (k := 96) (by decide) hb (by decide)
      (d := 5) (fun r => by omega) (fun s => by omega)
      (j := 711) (by simp [Fin.sum_univ_succ]) (by decide)

theorem Marked.exclude (h : Marked P Q F J)
    (hs : ∀ {f g u L k}, Tie P Q 3 4 9 1 2 → End P Q f g u L → GD.Jet 1 3 31 f k →
      Singular k.coeff) : False := by
  have hc := h.toFace.at_zero h.root (by decide)
  obtain ⟨U,V,path,_,t⟩ := hc.forced (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨hu,hv⟩ := path.trivial hc (by decide)
  subst U V
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.root] at hG
  have ht : Shifts 3 4 4 9 (center 0 P) (center 0 Q) P Q := by
    simp only [center,map_zero,add_zero,subst_id]
    exact .refl
  have hh := t.endForm hc ht h.first h.second (h.toFace.centered 0) hG (d := 1) rfl (by decide) rfl
  obtain ⟨f,g,e⟩ := hh.compress (q := 31) (by norm_num [h.jn]) (by decide) (by decide) (by decide) rfl
  obtain ⟨k,hk⟩ := GD.jet_exists 1 31 (by decide : 0 < 3) e.jet.base
  obtain ⟨a,ha,he⟩ := e.bracket
  have hd := GD.theta_le 4 3 f g
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hd
  have := e.small.low
  have := e.large.low
  have hp : TwoTwenty.Pure 3 4 f g a := ⟨e.small.base,e.large.base,by omega,by omega,ha,he⟩
  exact impossible hp hk (hs t e hk)

theorem Input.exclude (h : Input P Q R F J) : False :=
  h.marked.exclude (fun t e hk => h.singular t e hk)

end Nine

theorem nine (b : Routed P Q H z 3 4 70 15 70 15 5 1 5 4 9 ⟨70,5,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := b.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,W,a,h,_,_⟩ := Cover.full b.toBranch (γ := 6) rfl rfl
  let F := GD.unitLeading (col H)
  have ho (t : K) : (F.comp (X+C (z^5))).rootMultiplicity t = F.rootMultiplicity (t+z^5) := by
    rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  apply Nine.Input.exclude ⟨h.translate (z^5),?_,?_⟩
  · rw [ho,zero_add,hz]
  intro t ht
  rw [ho]
  exact hl _ (by simpa using ht)

end J2.ThreeFortyFour

module

public import J2.OneFortyFour.Stage

/-! # A simple root and an eightfold root at the integral slope -/

@[expose] public section
noncomputable section
namespace J2.OneFortyFour
open Residue Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] {P Q R S T L : Plane K} {J z α β : K}
  {G f W : Polynomial K} {n e i : ℕ}

abbrev Jet (P Q : Plane K) (W : Polynomial K) (J : K) := Poles.BridgeJet 9 P Q W J

theorem jet_chart (g : Jet P Q W J) : Chart P Q 2 3 12 3 9 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    g.first,g.second,J,g.jn,by norm_num; exact g.eqn⟩

theorem Stage.jet (g : Stage P Q R J) : Jet P Q (slice R 23) J := g.bridge.jet

theorem child_side (h : Bound (inward 1 1) P (-(n:ℤ))) :
    Bound (mixed 1 1) (child n P) n := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  rw [wt_mixed,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h d hd)),wt_inward]
  omega

theorem child_cap (h : Bound (inward 1 1) P (-(n:ℤ))) (ht : Level (dir 1 1) P i) :
    Bound (axis 0) (child n P) ((i:ℤ)-n) := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  have hh := ht d hd
  rw [wt_dir,dir_one] at hh
  rw [wt_axis,idx_left,Int.toNat_of_nonneg (sub_nonneg.mpr (h d hd)),wt_inward]
  omega

open MvPolynomial in
theorem child_step (h : Bound (inward 1 1) P (-(n:ℤ))) (hi : 1 < i) (z : K) :
    Bound (inward 1 1) (subst (x K) (shiftY i z) P) (-(n:ℤ)) ∧
    border (child n (subst (x K) (shiftY i z) P)) = border (child n P) := by
  have hx := bound_x K (inward 1 1)
  have hy := bound_shiftY (n := i) (w := inward 1 1)
    (by rw [inward_zero,inward_one]; omega) z
  have hb := h.subst hx hy
  refine ⟨hb,?_⟩
  rw [child,child,hb.border_reindex,h.border_reindex,h.face_subst hx hy]
  have hf : face (inward 1 1) (inward 1 1 1) (shiftY i z) = y K := by
    rw [shiftY,map_add,(isWeightedHomogeneous_X K (inward 1 1) 1).weightedHomogeneousComponent_same]
    have hn := ((hx.pow i).C_mul z).face_zero (by simp; omega : (i:ℤ)*inward 1 1 0 < inward 1 1 1)
    rw [hn,add_zero]
  rw [hf,(isWeightedHomogeneous_X K (inward 1 1) 0).weightedHomogeneousComponent_same]
  simp

def linearSix (z : K) (hz : z ≠ 0) : Family K :=
  ⟨X-C z,6,by simp [hz]⟩

theorem inner_block (hz : z ≠ 0)
    (hp : Bound (axis 0) P (↑(3*e:ℕ))) (hq : Bound (mixed 1 1) P (↑(9*e:ℕ)))
    (hl : Bound (inward 1 3) P (-↑(8*e:ℕ)))
    (ht : border P = (X^8*(X-C z))^e) : Block (revX (3*e) P) e (linearSix z hz) := by
  apply block hp hl ht
  intro i j hj hi
  simp only [linearSix,natDegree_X_sub_C]
  rcases hi with rfl|hi
  · omega
  have hh := hq _ hi
  rw [wt_mixed,idx_left,idx_right] at hh
  omega

structure Group (P Q : Plane K) (z α β : K) : Prop where
  nz : z ≠ 0
  an : α ≠ 0
  bn : β ≠ 0
  lowP : Bound (inward 1 1) P (-18)
  lowQ : Bound (inward 1 1) Q (-27)
  first : border (child 18 P) = C α*(X^8*(X-C z))^2
  second : border (child 27 Q) = C β*(X^8*(X-C z))^3

namespace Group
variable (h : Group P Q z α β)
include h

theorem step (a : K) (hi : 1 < i) :
    Group (subst (x K) (shiftY i a) P) (subst (x K) (shiftY i a) Q) z α β := by
  obtain ⟨hp,he⟩ := child_step (n := 18) h.lowP hi a
  obtain ⟨hq,hf⟩ := child_step (n := 27) h.lowQ hi a
  exact ⟨h.nz,h.an,h.bn,hp,hq,he.trans h.first,hf.trans h.second⟩

theorem chart_of_eqn (hj : J ≠ 0)
    (he : localJac 6 9 (child 18 P) (child 27 Q) = MvPolynomial.C J*x K^13) : Chart (child 18 P) (child 27 Q) 2 3 3 2 8 := by
  have hn : X^8*(X-C z) ≠ 0 := ((monic_X_pow 8).mul (monic_X_sub_C z)).ne_zero
  have hm : (X^8*(X-C z)).rootMultiplicity 0 = 8 := by
    rw [rootMultiplicity_mul hn,row_order_zero,natTrailingDegree_X_pow,rootMultiplicity_eq_zero (by simp [IsRoot,h.nz] :
      ¬(X-C z).IsRoot 0),add_zero]
  have hs {U : Plane K} {a : K} {r : ℕ} (ha : a ≠ 0)
      (he : border U = C a*(X^8*(X-C z))^r) : Starts U (r*8) := by
    have ht := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero r hn)
    exact ⟨he.symm ▸ ht,by rw [he,← row_order_zero,rootMultiplicity_mul ht,rootMultiplicity_C,
      order_pow hn,hm,zero_add]⟩
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,hs h.an h.first,
    hs h.bn h.second,J,hj,by norm_num; exact he⟩

theorem chart (g : Jet P Q W J) : Chart (child 18 P) (child 27 Q) 2 3 3 2 8 :=
  h.chart_of_eqn g.jn (g.equation h.lowP h.lowQ)

variable [CharZero K] [IsAlgClosed K]

theorem local_nonzero (hj : J ≠ 0)
    (he : localJac 6 9 (child 18 P) (child 27 Q) = MvPolynomial.C J*x K^13)
    {B V : Plane K} (hw : Piece (child 18 P) (child 27 Q) B V 18 30)
    (hv : entry V 3 17 = 0) : False := by
  have hb : border B = X^16*(X-C z)^2 := by
    refine hw.border_of_degree (by decide) ((monic_X_pow 16).mul ((monic_X_sub_C z).pow 2))
      ?_ h.an ?_
    · rw [natDegree_mul (monic_X_pow 16).ne_zero ((monic_X_sub_C z).pow 2).ne_zero]
      simp
    · rw [h.first,mul_pow,← pow_mul]
  have hc := coprime_linear (v := (X-C z)) (z := 0) (by simp [h.nz])
  rw [map_zero,sub_zero] at hc
  obtain ⟨B₁,B₂,R₁,R₂,h₁,h₂,e₁,_,hs⟩ := hw.split (k := 16) (l := 2)
    (by decide) (by decide) (monic_X_pow _) (natDegree_X_pow _) ((monic_X_sub_C z).pow 2)
    (by simp) hb hc.pow (by decide : 3 < 30)
  have hz : entry R₂ 3 (2-1) = 0 := by
    by_contra hh
    have hj : Source (child 18 P) (child 27 Q) 6 9 2 := ⟨J,by norm_num; exact he⟩
    exact absurd (h₂.global_weight (by decide) (by decide : 3+2*6 < 30) hh hj (by decide))
      (by decide)
  rw [hz,add_zero] at hs
  exact strong (h.chart_of_eqn hj he) he hj h₁ e₁ (hs.symm.trans hv)

theorem nonzero_jet (g : Jet P Q W J) : W.coeff 13 ≠ 0 := by
  intro hr
  obtain ⟨B,V,hw,hv⟩ : ∃ B V, Piece (child 18 P) (child 27 Q) B V 18 30 ∧ entry V 3 17 = 0 :=
    g.zoom h.lowP h.lowQ hr
  exact h.local_nonzero g.jn (g.equation h.lowP h.lowQ) hw hv

theorem nonzero (g : Stage P Q R J) : entry R 13 23 ≠ 0 := by
  rw [← slice_coeff]
  exact h.nonzero_jet g.jet

theorem no_box (g : Stage P Q R J) (hp : Level (dir 1 1) P 24)
    (hq : Level (dir 1 1) Q 36) : False := by
  have t := (eight (h.chart g.jet)).1
  have h₁ := (child_cap (n := 18) h.lowP hp).C_mul α⁻¹
  have h₂ := (child_cap (n := 27) h.lowQ hq).C_mul β⁻¹
  have u := inner_block (e := 2) h.nz h₁ ((child_side (n := 18) h.lowP).C_mul _)
    (t.first.C_mul _) (by rw [map_mul,border_C,h.first,← mul_assoc,← map_mul,
      inv_mul_cancel₀ h.an,map_one,one_mul])
  have v := inner_block (e := 3) h.nz h₂ ((child_side (n := 27) h.lowQ).C_mul _)
    (t.second.C_mul _) (by rw [map_mul,border_C,h.second,← mul_assoc,← map_mul,
      inv_mul_cancel₀ h.bn,map_one,one_mul])
  have hj := revX_jac (J := α⁻¹*β⁻¹*J)
    (by rw [localJac_scale,g.equation h.lowP h.lowQ,← mul_assoc,← map_mul]) h₁ h₂
  obtain ⟨_,_,ha,hb⟩ := scaled_pair u v hj
  obtain ⟨_,_,_,_,hc⟩ := NinetyNine.Eight.small ha hb hj
  obtain ⟨L',_,H,p,d,hl,_,hH,hp,_,hG,hd⟩ := hc.relation (by intro x _; simp [linearSix])
    (by simp [linearSix]) (by simp [linearSix])
    (mul_ne_zero (mul_ne_zero (inv_ne_zero h.an) (inv_ne_zero h.bn)) g.jn)
  simp only [linearSix,natDegree_X_sub_C] at hd hG
  exact no_fourth hl (by omega) hH hp

theorem impossible (g : Stage P Q R J) : False := by
  obtain ⟨_,_,_,g',h',hp,hq⟩ := g.lower (h.nonzero g)
    (fun U V => Group U V z α β) h (fun a hi _ hg => hg.step a hi)
  exact h'.no_box g' hp hq

end Group
end J2.OneFortyFour

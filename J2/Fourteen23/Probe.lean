module

public import J2.Fourteen23.Rows
public import J2.Poles.SingleMoment
public import J2.DoubleRim.Residue
public import J2.DoubleRim.Root

/-! # Testing a single fourteenfold centre against weighted residues -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H G : Plane K}
    {f : K[X]} {J z d : K} {i w n : ℕ}

structure Heavy (P Q : Plane K) (f : K[X]) (J z : K) : Prop
    extends Face 2 3 10 4 20 P Q f J where
  root : f.rootMultiplicity z = 14
  other : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2

theorem Heavy.only (h : Heavy P Q f J z) (hi : i ≤ 14)
    (ht : AtIndex P (G*Q) 40 256 i 0) :
    Value (center z P) (center z (G*Q)) 28 256 i 0 := by
  obtain ⟨B,R,hw,he⟩ := ht
  have hb := hw.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have hh : (border B).rootMultiplicity z = 28 := by rw [hb,order_pow h.monic.ne_zero,h.root]
  rw [← he]
  apply hw.select_power hh (by decide) (by decide) (by omega : i+2*(2*10) < 256)
    (h.source.multiple _)
  intro t ht _
  rw [hb,order_pow h.monic.ne_zero]
  have := h.other t ht
  interval_cases f.rootMultiplicity t <;> constructor <;> omega

theorem Heavy.tie (h : Heavy P Q f J z) :
    Tie (center z P) (center z Q) 2 3 14 2 3 := by
  have hc := h.chart h.root (by decide)
  obtain ⟨U,V,path,_,t⟩ := hc.forced (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨hu,hv⟩ := path.trivial hc (by decide)
  rwa [hu,hv] at t

theorem Heavy.probe (h : Heavy P Q f J z) (hg : MomentLead 2 3 w (center z G))
    (hn : 5 ≤ n) (hn' : n < 8) (hw : 3*n = 15+w) (hi : i = 2*n)
    (ht : AtIndex P (G*Q) 40 256 i 0) : False := by
  have hv := h.only (by omega) ht
  rw [map_mul] at hv
  have t := h.tie
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [h.root] at hF
  have form := t.endForm (h.chart h.root (by decide)) .refl h.first h.second
    (h.centered z) hF (d := 2) rfl (by decide) rfl
  obtain ⟨hb,hb'⟩ := hg.1.initial_mul t.second
  obtain ⟨T,hT,hz,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first hb
    (by omega) (by omega) form.da
  rw [hb',hg.2] at hdiv
  rw [zero_mul] at hz
  exact moment form (by norm_num [h.jn]) hn hn' (by omega) hT hdiv hz

omit [CharZero K] [IsAlgClosed K] in
theorem shift_rim (h : Rim n P d) (z : K) : Rim n (center z P) d := by
  have he : tilt d (center z P) = center z (tilt d P) := by
    simp [tilt,center,shiftY,subst_subst,add_right_comm]
  exact ⟨h.width.subst (bound_x _ _) (bound_center (by decide) z),
    he.symm ▸ h.other.subst (bound_x _ _) (bound_center (by decide) z),
    fun e => (h.same e).subst (bound_x _ _) (bound_center (by decide) z)⟩

theorem Heavy.rim (h : Heavy P Q f J z) (hm : MonicY P 40)
    (hp : Rim 20 P d) (hq : Rim 30 Q d) : False := by
  have hc : MomentLead 2 3 6 (center z (center (-z) (quadWeight d ^ 3))) := by
    rw [center,center,subst_subst]
    simp only [subst_x,map_add,subst_y,subst_C,map_neg,add_neg_cancel_right,
      subst_id]
    have ht := MomentLead.quad (α := d) (by decide : 2 < 3)
    exact ⟨ht.1.inward_power 3,by rw [ht.1.initial_power 3,ht.2,← pow_mul,Nat.mul_comm]⟩
  exact h.probe hc (by decide : 5 ≤ 7) (by decide) rfl (i := 14) rfl
    (Rim.vanish hm hp ((shift_rim ((Rim.quadratic d).2.power 3) (-z)).mul hq)
      (by decide) (by decide) (by decide) 256)

end J2.Fourteen23

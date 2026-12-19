module

public import J2.TwoSixteen.Sixth
public import J2.Residue.RowPoles
public import J2.Residue.AtFace
public import J2.RatioMoment.Zoom

/-! # The ninth local moment bounds the pole of the eightfold branch -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue Poles Cluster GD Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem weighted_before_nine {i q : ℕ} {v : K} (h : Chart P Q 2 3 8 3 8) (hn : Parent P 2 8 2)
    (hi : i ≤ 9) (hq : 3*i < q+27) (hv : Value P (y K^q*Q) 16 100 i v) : v = 0 := by
  obtain ⟨H,L,t,u,g,h₀,ho,hl⟩ := unique_split h hn (by decide)
    (show live 2 3 8 3 2 0 1 8 = [⟨1,3,16,8,5,[1]⟩] by decide +kernel) (by decide)
  have hc : Chart (focus 1 3 16 P) (focus 1 3 24 Q) 2 3 16 8 5 := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      h.child t u g 0 h₀ (by decide)
  by_cases he : 3*i+15 < q+24
  · apply hv.early (n := 3*i+16) (by decide) t.ap t.bp t.first _ (by omega) (by omega)
    exact (((bound_y _ _).pow q).mul t.second).mono (by simp; omega)
  let j := 3*i+15-(q+24)
  have hj : j < 18 := by dsimp [j]; omega
  have hs : RatioMoment.Step 3 16 24 P Q (focus 1 3 16 P) (focus 1 3 24 Q) :=
    ⟨t.bp,by decide,by simpa using t.first,by simpa using t.second,
      1,1,one_ne_zero,one_ne_zero,by simp,by simp⟩
  obtain ⟨a,ha',B,W,hw,he⟩ := hs.descend hv (j := j) (M := 100)
    (by dsimp [j]; omega) (by omega)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := g.normalized t
  have hb := hw.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hx (w : K) : (border B).rootMultiplicity w =
      2*(unitLeading (col H)).rootMultiplicity w := by
    rw [hb,order_pow hm.ne_zero]
  have hz : (border B).rootMultiplicity 0 = 10 := by
    rw [hx,unit_order (g.col_ne t.bp),h₀]
  have hv' := hw.select_power hz (by decide) (by decide) (by omega : j+2*(2*16) < 100)
    ((h.focus_source t u).multiple _) (by
      intro w hw _
      rw [hx,ho.order hw]
      have hd : L.natDegree = 1 := by rw [← masses_total,hl]; rfl
      have ht := order_le_degree L (w^3)
      constructor
      · omega
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (by omega : (↑(2*16:ℕ):ℤ)+j-↑(3*16:ℕ) ≤ 2) (by positivity))
      omega)
  simp only [center,map_zero,add_zero,subst_id,he] at hv'
  obtain ⟨_,_,path,_,t'⟩ := hc.forced (by decide +kernel)
    (by decide : Nat.Coprime 3 1) (by decide)
  obtain ⟨W,_,hv''⟩ := path.weighted hv' (by decide)
  have hW : Bound (inward 3 1) W 0 := by
    intro d _
    rw [wt_inward]
    omega
  apply (mul_eq_zero.mp _).resolve_left ha'
  exact hv''.early (n := 15) (by decide) t'.ap t'.bp t'.first
    ((hW.mul t'.second).mono (by decide)) (by omega) (by decide)

theorem before_nine {i : ℕ} {v : K} (h : Chart P Q 2 3 8 3 8) (hn : Parent P 2 8 2)
    (hi : i < 9) (hv : Value P Q 16 100 i v) : v = 0 :=
  weighted_before_nine h hn hi.le (q := 0) (by omega) (by simpa)

theorem eight_pole {g : ℕ} (h : Branch P Q H z g 2 3 56 16 4 1 8 3 8) :
    PoleLimit P Q 32 21 56 := by
  intro R W hp hr hd
  obtain ⟨U,V,T,S,J,g,hw,hT,hx⟩ := h.face_piece hp (by decide)
    (e := 12) rfl (N := 100) (by decide) hr
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 2) (by decide) (by decide +kernel)
  have hh := Cover.positive_zero h
  have ho : (unitLeading (col H)).rootMultiplicity 0 = 1 ∨
      (unitLeading (col H)).rootMultiplicity 0 = 2 := by omega
  have hn : Parent (center (z^4) U) 2 8 2 := parent_of_order (by decide) g.monic.ne_zero
    g.first (w := 0) (by rcases ho with he|he <;> simp [he]) _
  have hs (w : K) : (border T).rootMultiplicity w =
      2*(unitLeading (col H)).rootMultiplicity w := by
    rw [hT,g.first,order_pow g.monic.ne_zero]
  have hm : (border T).rootMultiplicity (z^4) = 16 := by rw [hs,hz]
  have hv (i : ℕ) (hi : i ≤ 9) : Value (center (z^4) U) (center (z^4) V) 16 100 i
      (entry S i 31) := by
    apply hw.select hm (by decide) (by decide) (by omega : i+2*(2*8) < 100) g.source
    intro t ht _
    rw [hs]
    have := hl t ht
    interval_cases i <;> norm_num <;> omega
  have he : X^9 ∣ slice S 31 := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact before_nine (g.chart hz (by decide)) hn hi (hv i hi.le)
  have hu : (slice S 31).coeff 9 ≠ 0 := by
    rw [slice_coeff]
    intro hn'
    have hv' := hv 9 le_rfl
    rw [hn'] at hv'
    exact TwoSixteen.inner (g.chart hz (by decide)) hn hv'
  obtain ⟨hne,hb⟩ := hx.ramified_order (by decide) hd (by decide : 9 < 100) he hu
  exact ⟨hne,by norm_num at hb ⊢; omega⟩

end J2.ThreeThirtyNine

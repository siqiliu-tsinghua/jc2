module

public import J2.Fourteen23.Probe
public import J2.ThreeSixes.Frame
public import J2.Path.SingleOrbit

/-! # Every surviving common expansion first meets the source at 46 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue CommonRow ThreeSixes

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H G : Plane K}
    {f : K[X]} {J z d : K} {i w n : ℕ}
variable {l : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem shear (hi : Index 2 3 10 46 P Q f i) (a : K) (hl : 0 < l) :
    Index 2 3 10 46 (subst (x K) (shiftY l a) P) (subst (x K) (shiftY l a) Q) f i := by
  obtain ⟨F,g,he,hw,hs⟩ := hi.witness
  obtain ⟨T,ht,hb⟩ := hw.eq
  refine ⟨hi.pos,hi.bound,hi.primitive,F,g,he,⟨hw.ne,subst (x K) (shiftY l a) T,?_,
    (border_shear _ hl a).trans hb⟩,hs⟩
  rw [he.move,ht,map_mul,map_pow,subst_x]

private theorem before (h : Full P Q R f J) (h₀ : f.rootMultiplicity 0 = 2)
    (hi : Index 2 3 10 46 P Q f i) (hlt : i < 46) {w : Weight}
    (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P 40) :
    ∃ a : K, PureRow w P 40 a :=
  (outside_of_index h.toFace h₀ hi hlt).2.pure_four rfl h.equation h.jn (by decide) hx hy hp

theorem diagonal (h : Full P Q R f J) (h₀ : f.rootMultiplicity 0 = 2)
    (hi : Index 2 3 10 46 P Q f i) (hlt : i < 46) (hl : 1 ≤ l) (hu : l ≤ 6)
    (hp : Level (dir 1 l) P 40) :
    ∃ U V W, Full U V W f J ∧ Index 2 3 10 46 U V f i ∧ Level (dir 1 1) U 40 := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,h,hi,by simpa using hp⟩
  | succ k hk ih =>
    obtain ⟨a,ha⟩ := before h h₀ hi hlt (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hf,hm⟩ := ha.translate hp (by simp) (n := k+1) (by simp)
    have hs := h.shear (by omega) hu a
    refine ih hs (shear hi a (by omega)) (by omega) (advance hf hm (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu' ht h'
    apply before hs h₀ (shear hi a (by omega)) hlt _ _ h'
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have hk' : (1:ℤ) ≤ k := by omega
    nlinarith

theorem last (h : Full P Q R f J) (h₀ : f.rootMultiplicity 0 = 2)
    (hz : f.rootMultiplicity z = 14) (hs : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2)
    (hi : Index 2 3 10 46 P Q f i) : i = 46 := by
  refine hi.bound.eq_or_lt.resolve_right fun hlt => ?_
  obtain ⟨U,V,W,g,hg,hp⟩ := diagonal h h₀ hi hlt (by decide : 1 ≤ 6) le_rfl h.table.first
  have ht (b : K) : Full (tilt b U) (tilt b V) (tilt b W) f J := g.shear (by decide) (by decide) b
  have h₁ (b : K) := outside_of_index (ht b).toFace h₀ (shear hg b (by decide)) hlt
  have h₃ (b : K) : Top (dir 1 1) (tilt b U) 40 :=
    top_of_mem (by simpa [Level] using hp.tilt (by decide) b) (h₁ b).2.vertex (by simp [wt_idx])
  have h₄ (b : K) : tilt b V ≠ 0 := fun he => (g.monic.pow 3).ne_zero
    (by rw [← (ht b).second,he,map_zero])
  have h₅ : (faceCol (dir 1 1) 40 U).natDegree = 40 := by
    simpa using hp.faceCol_degree (outside_of_index g.toFace h₀ hg hlt).2.vertex (by decide) (by decide)
  obtain ⟨a,d,hU,hV⟩ := two_rims (by decide : 0 < 20) (by decide : 0 < 30) (Q := V) h₅
    (fun b => ⟨h₃ b,(h₁ b).2.orders,(h₁ b).1,h₄ b⟩)
  exact Heavy.rim ⟨(ht a).toFace,hz,hs⟩ (ht a).table.monic hU hV

theorem enter (h : Branch P Q H z 110 2 3 90 20 5 1 10 4 14) :
    ∃ U V W f J, Full U V W f J ∧ Heavy U V f J (z^5) ∧
      f.rootMultiplicity 0 = 2 ∧ Index 2 3 10 46 U V f 46 := by
  obtain ⟨U,V,W,J,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨hz,hs⟩ := h.single_orbit (l := 2) (by decide) (by decide +kernel)
  obtain ⟨L,κ,ho,ht⟩ := h.positions
  have hm : ((Sieve.Edge.mk 90 20 5 1 10 4 14).corners 2 3).all (fun t =>
      t.2.sum == 18) = true := by decide +kernel
  have he := beq_iff_eq.mp (List.all_eq_true.mp hm _ (h.corners ho ht))
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    rw [(h.column_positions ho).order_zero,← Opposite.masses_total,he]
  obtain ⟨i,hi⟩ := CommonRow.index g.toFace (z := z^5) (by omega) (by omega)
  obtain rfl := last g h₀ hz hs hi
  exact ⟨_,_,_,_,_,g,⟨g.toFace,hz,hs⟩,h₀,hi⟩

end J2.Fourteen23

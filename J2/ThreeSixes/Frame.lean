module

public import J2.ThreeSixes.Exterior
public import J2.Cover.Full
public import J2.DoubleRim.Division

/-! # Two opposite width bounds while keeping the first finite layers -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixes
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] {P Q R U V W A B H S T G E L : Plane K}
    {f g p q : K[X]} {z w t d a b c j J : K} {i k m n l : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

abbrev Full (P Q R : Plane K) (f : K[X]) (J : K) := Data 2 3 10 4 20 6 P Q R f J

structure Roots (f : K[X]) (z : K) : Prop where
  six : f.rootMultiplicity z = 6
  origin : f.rootMultiplicity 0 = 2
  masses : ∀ t, f.rootMultiplicity t = 0 ∨ f.rootMultiplicity t = 2 ∨
    f.rootMultiplicity t = 6

structure Frame (P Q : Plane K) (f : K[X]) (J z a d : K) : Prop where
  face : Face 2 3 10 4 20 P Q f J
  roots : Roots f z
  left : Rim 20 P d
  right : Rim 30 Q d
  low : Bound (inward 2 1) (tilt (-a) P) (-8)
  high : Bound (inward 2 1) (tilt (-a) Q) (-12)

variable [IsAlgClosed K]

private theorem before (h : Full P Q R f J) (r : Roots f z) {w : Weight}
    (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P 40) :
    ∃ a : K, PureRow w P 40 a :=
  (outside h.toFace r.six r.origin).2.pure_four rfl h.equation h.jn (by decide) hx hy hp

theorem diagonal (h : Full P Q R f J) (r : Roots f z) (hl : 1 ≤ l) (hu : l ≤ 6)
    (hp : Level (dir 1 l) P 40) (hb : Bound (inward 2 1) P (-8))
    (hc : Bound (inward 2 1) Q (-12)) :
    ∃ U V W, Full U V W f J ∧ Level (dir 1 1) U 40 ∧
      Bound (inward 2 1) U (-8) ∧ Bound (inward 2 1) V (-12) := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,h,by simpa using hp,hb,hc⟩
  | succ k hk ih =>
    obtain ⟨a,ha⟩ := before h r (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hf,hm⟩ := ha.translate hp (by simp) (n := k+1) (by simp)
    have hs := h.shear (by omega) hu a
    have hw : (↑(k+1:ℕ):ℤ)*inward 2 1 0 ≤ inward 2 1 1 := by simp [inward];omega
    refine ih hs (by omega) (advance hf hm (by decide) (by simp) rfl (by simp) ?_)
      (hb.subst (bound_x _ _) (bound_shiftY hw a))
      (hc.subst (bound_x _ _) (bound_shiftY hw a))
    intro u t hu' ht h'
    apply before hs r _ _ h'
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have hk' : (1:ℤ) ≤ k := by omega
    nlinarith

theorem frame (h : Full P Q R f J) (r : Roots f z)
    (hb : Bound (inward 5 1) P (-20)) (hc : Bound (inward 5 1) Q (-30)) :
    ∃ U V a d, Frame U V f J z a d := by
  obtain ⟨U,V,W,g,hp,hu,hv⟩ := diagonal h r (by decide : 1 ≤ 6) le_rfl h.table.first
    (weaken (k := 4) hb (by decide) (by decide)) (weaken (k := 6) hc (by decide) (by decide))
  have ht (b : K) : Full (tilt b U) (tilt b V) (tilt b W) f J := g.shear (by decide) (by decide) b
  have h₁ (b : K) := outside (ht b).toFace r.six r.origin
  have h₃ (b : K) : Top (dir 1 1) (tilt b U) 40 :=
    top_of_mem (by simpa [Level] using hp.tilt (by decide) b) (h₁ b).2.vertex (by simp [wt_idx])
  have h₄ (b : K) : tilt b V ≠ 0 := fun he => (g.monic.pow 3).ne_zero
    (by rw [← (ht b).second,he,map_zero])
  have h₅ : (faceCol (dir 1 1) 40 U).natDegree = 40 := by
    simpa using hp.faceCol_degree (outside g.toFace r.six r.origin).2.vertex (by decide) (by decide)
  obtain ⟨a,d,hU,hV⟩ := two_rims (by decide : 0 < 20) (by decide : 0 < 30) (Q := V) h₅
    (fun b => ⟨h₃ b,(h₁ b).2.orders,(h₁ b).1,h₄ b⟩)
  exact ⟨_,_,a,d,(ht a).toFace,r,hU,hV,by simpa [tilt_add] using hu,
    by simpa [tilt_add] using hv⟩

theorem enter (h : Branch P Q H z 110 2 3 90 20 5 1 10 4 6) :
    ∃ U V f J a d, Frame U V f J (z^5) a d := by
  obtain ⟨b,c,_,J,g⟩ := Cover.full_coordinates h (γ := 6) rfl rfl
  suffices r : Roots (GD.unitLeading (col H)) (z^5) by
    obtain ⟨_,_,_,_,hf⟩ := frame g r (Cover.original_bound h.leading_left.bound b)
      (Cover.original_bound h.leading_right.bound c)
    exact ⟨_,_,_,_,_,_,hf⟩
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  have hm : ((Sieve.Edge.mk 90 20 5 1 10 4 6).corners 2 3).all (fun t =>
      t.2.sum == 18 && t.2.all fun i => decide (i = 2 ∨ i = 6)) = true := by decide +kernel
  have he := List.all_eq_true.mp hm _ (h.corners ho hz)
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨hs,hl⟩ := he
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    rw [ht.order_zero,← Opposite.masses_total]
    rw [hs]
  refine ⟨by rw [ht.order (pow_ne_zero 5 h.root_ne),pow_one,hz],h₀,?_⟩
  intro t
  by_cases hn : t = 0
  · exact .inr (.inl (hn ▸ h₀))
  rw [ht.order hn,pow_one]
  rcases Nat.eq_zero_or_pos (L.rootMultiplicity t) with hv|hv
  · exact .inl hv
  have hv' := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem ht.ne).mpr hv,rfl⟩
  exact .inr (of_decide_eq_true (List.all_eq_true.mp hl _ hv'))

end J2.ThreeSixes

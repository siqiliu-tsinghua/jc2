module

public import J2.Fourteen360.Light
public import J2.Poles.DoubleBox
public import J2.Five357.Weight

/-! # The terminal child and the two exterior centers with the light chart retained -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {β J : K} {l : ℕ} {w : Weight}

namespace Original

variable (h : Original P Q R β J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem root : (X^14*(X+C β)^2).rootMultiplicity 0 = 14 := by
  have hp := X_add_C_ne_zero β
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hp)),
    order_pow X_ne_zero,row_order_zero,natTrailingDegree_X,mul_one,order_pow hp,
    rootMultiplicity_eq_zero (by simp [IsRoot,h.nz]),mul_zero,add_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem pair : (X^14*(X+C β)^2).rootMultiplicity (-β) = 2 := by
  classical
  have hp := X_add_C_ne_zero β
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hp)),
    order_pow X_ne_zero,rootMultiplicity_eq_zero (by simp [IsRoot,h.nz]),mul_zero,zero_add,
    show X+C β = X-C (-β) by simp,order_pow (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C,ite_eq_left rfl,mul_one]

theorem guide : Guides P 24 Q 40 40 ∧ OuterOrders P 48 24 :=
  h.data.outer_orders (by decide) (by decide) (by decide) (z := 0)
    (by rw [h.root]; decide) (by rw [h.root]; decide)

theorem before (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P 48) :
    ∃ a : K, PureRow w P 48 a :=
  DoubleRim.pure h.guide.2 rfl h.data.equation h.data.jn rfl hx hy hp

theorem diagonal (hl : 1 ≤ l) (hu : l ≤ 5) (hp : Level (dir 1 l) P 48) :
    ∃ U V W, Original U V W β J ∧ Level (dir 1 1) U 48 := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,h,by simpa using hp⟩
  | succ k hk ih =>
    obtain ⟨a,ha⟩ := h.before (by simp) (by simp; omega) hp
    obtain ⟨hb,hf⟩ := ha.translate hp (by simp) (n := k+1) (by simp)
    have hs := h.shift (by omega) hu a
    refine ih hs (by omega) (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu' ht he
    apply hs.before _ _ he
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have hk' : (1:ℤ) ≤ k := by omega
    nlinarith

theorem side : ∃ U V R d, Original U V R β J ∧ Input 3 U V R (X^14*(X+C β)^2) J (-β) d := by
  obtain ⟨U,V,W,g,hp⟩ := h.diagonal (l := 5) (by decide) le_rfl h.data.table.first
  have ht (b : K) : Original (tilt b U) (tilt b V) (tilt b W) β J :=
    g.shift (by decide) (by decide) b
  have h₁ (b : K) := (ht b).guide
  have h₂ (b : K) : Level (dir 1 1) (tilt b U) 48 := hp.tilt (by decide) b
  have h₃ (b : K) : Top (dir 1 1) (tilt b U) 48 :=
    top_of_mem (by simpa [Level] using h₂ b) (h₁ b).2.vertex (by simp [wt_idx])
  have h₄ (b : K) : tilt b V ≠ 0 := fun he => (g.data.monic.pow 5).ne_zero
    (by rw [← (ht b).data.second,he,map_zero])
  have h₅ : (faceCol (dir 1 1) (↑(2*24:ℕ)) U).natDegree = 2*24 := by
    simpa using hp.faceCol_degree g.guide.2.vertex (by decide) (by decide)
  obtain ⟨b,d,hU,hV⟩ := two_rims (by decide : 0 < 24) (by decide : 0 < 40) (Q := V) h₅
    (fun b => ⟨h₃ b,(h₁ b).2.orders,(h₁ b).1,h₄ b⟩)
  have hq := (h₁ b).1.double (by decide) (h₁ b).2.vertex (h₄ b)
    (by decide : 0 < 1) (by decide) (h₂ b)
  exact ⟨_,_,_,d,ht b,(ht b).data,neg_ne_zero.mpr h.nz,h.root,h.pair,h₂ b,hq,hU,hV⟩

end Original

open TwoTen.Ten in
theorem frame (h : Branch P Q R β 72 3 5 56 16 4 1 8 3 14) :
    ∃ (U V T : Plane K) (J w d c : K),
      Original U V T w J ∧ c ≠ 0 ∧ Box U 24 6 d ∧ Box V 40 10 d ∧
      Starts (center c (focus 1 2 42 U)) 21 ∧ Starts (center c (focus 1 2 70 V)) 35 ∧
      Tie (center c (focus 1 2 42 U)) (center c (focus 1 2 70 V)) 3 5 7 1 5 := by
  obtain ⟨_,_,_,w,J,g⟩ := original h
  obtain ⟨U,V,T,d,t,o⟩ := g.side
  obtain ⟨f,L,s,ho,hl⟩ := o.sevens
  obtain ⟨c,hc,he⟩ := Cluster.realize (n := 7) (L := L) (b := 2) (i := 0) s.monic.ne_zero
    (by simpa [GD.unitLeading,s.monic.leadingCoeff] using ho) (by simp [hl])
  have h₇ := s.child c 7 he (by decide)
  obtain ⟨_,_,p,_,u⟩ := h₇.forced (by decide +kernel) (by decide : Nat.Coprime 1 5) rfl
  obtain ⟨rfl,rfl⟩ := Sixfold.same p u (by decide)
  exact ⟨U,V,T,J,w,d,c,t,hc,⟨o.levelP,o.rimP.width,o.rimP.other,o.rimP.same,s.tie.first⟩,
    ⟨o.levelQ,o.rimQ.width,o.rimQ.other,o.rimQ.same,s.tie.second⟩,h₇.first,h₇.second,u⟩

end J2.Fourteen360

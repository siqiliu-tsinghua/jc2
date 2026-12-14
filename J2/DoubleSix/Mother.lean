module

public import J2.Cover.Full
public import J2.Cover.Axis
public import J2.Poles.NestedSplit
public import J2.Poles.Outer
public import J2.Path.Witness
public import J2.Cluster.Unique

/-! # Lowering the eighteenfold column while keeping the double cover -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

structure Mother (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Face 2 3 18 7 18 P Q f J where
  nz : z ≠ 0
  fixed : f.rootMultiplicity 0 = 2
  heavy : ∀ t, t^2 = z^2 → f.rootMultiplicity t = 6
  light : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 2
  parityP : Congruent P 2 36
  parityQ : Congruent Q 2 54

variable [CharZero K] [IsAlgClosed K]

namespace Mother
variable (h : Mother P Q f J z)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem upper : Upper 36 54 1 7 P Q (f^2) (f^3) J := by
  have hn := pow_ne_zero 2 h.monic.ne_zero
  have hd : (f^2).natDegree = 36 := by rw [natDegree_pow,h.degree]
  refine ⟨h.first,h.second,hn,pow_ne_zero _ h.monic.ne_zero,by decide,by decide,hd,
    not_full_of_order hn (z := 0) ?_ ?_,by decide,by decide,?_,h.jn,h.equation⟩
  · rw [order_pow h.monic.ne_zero,h.fixed]; decide
  · rw [order_pow h.monic.ne_zero,h.fixed,hd]; decide
  intro u _ hu
  omega

theorem lower (hi : 1 ≤ i) (hp : Level (dir 1 i) P 36) :
    ∃ U V, Mother U V f J z ∧ Level (dir 1 1) U 36 ∧ Level (dir 1 1) V 54 := by
  induction i,hi using Nat.le_induction generalizing P Q with
  | base =>
    have g := h.upper
    exact ⟨P,Q,h,hp,g.outer.1.bound_at g.mp g.lp g.vertex
      (fun hz => g.gn (by rw [← g.second,hz,map_zero])) hp⟩
  | succ i hi ih =>
    obtain ⟨u,hu⟩ := h.upper.pure (by simp) (by simp; omega) hp
    have hs := h.parityP.pure_shift hu (by decide)
    have ht : Mother _ _ f J z := ⟨h.toFace.shear u (by omega : 0 < i+1),
      h.nz,h.fixed,h.heavy,h.light,h.parityP.shift hs,h.parityQ.shift hs⟩
    obtain ⟨hb,he⟩ := hu.translate hp (by simp) (n := i+1) (by simp)
    refine ih ht (advance hb he (by decide) (by simp) rfl (by simp) ?_)
    intro a b ha hb hs
    apply ht.upper.pure _ _ hs
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_one,one_mul,Nat.cast_add]
    nlinarith

omit [CharZero K] [IsAlgClosed K] in
theorem index : Parent (center z P) 2 18 2 :=
  parent_of_order (by decide) h.monic.ne_zero h.first
    (w := 0) (by rw [h.fixed]) z

end Mother

theorem input (g : Routed P Q H z 2 3 72 18 72 18 9 2 18 7 6 ⟨72,18,[]⟩) :
    ∃ U V J t, Mother U V (GD.unitLeading (col H)) J t ∧
      Level (dir 1 1) U 36 ∧ Level (dir 1 1) V 54 := by
  have h := g.toBranch
  obtain ⟨b,d,R,J,hd⟩ := Cover.full_coordinates h (γ := 11) rfl rfl
  obtain ⟨L,_,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  have hl := ht.total
  rw [GD.unit_degree h.col_ne,h.col_degree] at hl
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    have := Cover.positive_zero h
    rw [ht.order_zero] at this ⊢
    omega
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z^9) (by decide : 0 < 2)
  have hn : w ≠ 0 := fun he => pow_ne_zero 9 h.root_ne (by rw [← hw,he]; simp)
  have h₁ (t : K) (he : t^2 = w^2) : (GD.unitLeading (col H)).rootMultiplicity t = 6 := by
    have ht' : t ≠ 0 := fun e => pow_ne_zero 2 hn (by rw [← he,e]; simp)
    rw [ht.order ht',he,hw,hz]
  have h₂ (t : K) (he : t^2 ≠ w^2) : (GD.unitLeading (col H)).rootMultiplicity t ≤ 2 := by
    by_cases ht' : t = 0
    · rw [ht',h₀]
    rw [ht.order ht']
    have hh := Cover.two_orders ht.ne he
    rw [hw,hz] at hh
    have := Cover.positive_zero h
    rw [ht.order_zero] at this
    omega
  have hh : Mother _ _ _ _ _ := ⟨hd.toFace,hn,h₀,h₁,h₂,
    Cover.scaled (Cover.parity (by decide) h.leading_left.bound) b,
    Cover.scaled (Cover.parity (by decide) h.leading_right.bound) d⟩
  obtain ⟨U,V,hg⟩ := hh.lower (by decide : 1 ≤ 11) hd.table.first
  exact ⟨U,V,J,w,hg⟩

end J2.DoubleSix

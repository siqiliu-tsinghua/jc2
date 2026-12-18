module

public import J2.OneFifty.Endgame
public import J2.Cover.Full
public import J2.Cover.Axis
public import J2.Poles.NestedSplit
public import J2.Poles.Outer
public import J2.Path.Witness
public import J2.Cluster.Unique

/-! # Lowering the 3:4 eighteenfold column while keeping the double cover -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

structure Mother (k : ℕ) (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Face 3 4 18 7 18 P Q f J where
  nz : z ≠ 0
  fixed : f.rootMultiplicity 0 = 2
  heavy : ∀ t, t^2 = z^2 → f.rootMultiplicity t = k
  light : ∃ w, w ≠ z^2 ∧ ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 2 ∨
    (k = 4 ∧ f.rootMultiplicity t = 4 ∧ t^2 = w)
  parityP : Congruent P 2 54
  parityQ : Congruent Q 2 72

variable [CharZero K] [IsAlgClosed K]

namespace Mother
variable (h : Mother k P Q f J z)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem upper : Upper 54 72 1 7 P Q (f^3) (f^4) J := by
  have hn := pow_ne_zero 3 h.monic.ne_zero
  have hd : (f^3).natDegree = 54 := by rw [natDegree_pow,h.degree]
  refine ⟨h.first,h.second,hn,pow_ne_zero _ h.monic.ne_zero,by decide,by decide,hd,
    not_full_of_order hn (z := 0) ?_ ?_,by decide,by decide,?_,h.jn,h.equation⟩
  · rw [order_pow h.monic.ne_zero,h.fixed]; decide
  · rw [order_pow h.monic.ne_zero,h.fixed,hd]; decide
  intro u _ hu
  omega

theorem lower (hi : 1 ≤ i) (hp : Level (dir 1 i) P 54) :
    ∃ U V, Mother k U V f J z ∧ Level (dir 1 1) U 54 ∧ Level (dir 1 1) V 72 := by
  induction i,hi using Nat.le_induction generalizing P Q with
  | base =>
    have g := h.upper
    exact ⟨P,Q,h,hp,g.outer.1.bound_at g.mp g.lp g.vertex
      (fun hz => g.gn (by rw [← g.second,hz,map_zero])) hp⟩
  | succ i hi ih =>
    obtain ⟨u,hu⟩ := h.upper.pure (by simp) (by simp; omega) hp
    have hs := h.parityP.pure_shift hu (by decide)
    have ht : Mother k _ _ f J z := ⟨h.toFace.shear u (by omega : 0 < i+1),
      h.nz,h.fixed,h.heavy,h.light,h.parityP.shift hs,h.parityQ.shift hs⟩
    obtain ⟨hb,he⟩ := hu.translate hp (by simp) (n := i+1) (by simp)
    refine ih ht (advance hb he (by decide) (by simp) rfl (by simp) ?_)
    intro a b ha hb hs
    apply ht.upper.pure _ _ hs
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_one,one_mul,Nat.cast_add]
    nlinarith

omit [CharZero K] [IsAlgClosed K] in
theorem index (t : K) : Parent (center t P) 3 18 2 :=
  parent_of_order (by decide) h.monic.ne_zero h.first
    (w := 0) (by rw [h.fixed]) t

end Mother

theorem input (g : Routed P Q H z 3 4 72 18 72 18 9 2 18 7 k ⟨72,18,[]⟩)
    (hk : k = 4 ∨ k = 6 ∨ k = 8) :
    ∃ U V J t, Mother k U V (GD.unitLeading (col H)) J t ∧
      Level (dir 1 1) U 54 ∧ Level (dir 1 1) V 72 := by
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
  have h₁ (t : K) (he : t^2 = w^2) : (GD.unitLeading (col H)).rootMultiplicity t = k := by
    have ht' : t ≠ 0 := fun e => pow_ne_zero 2 hn (by rw [← he,e]; simp)
    rw [ht.order ht',he,hw,hz]
  have hc : ((Sieve.Edge.mk 72 18 9 2 18 7 k).corners 3 4).all
      (fun x => x.2.all fun j => decide (j ≤ 2 ∨ j = k)) = true := by
    rcases hk with rfl|rfl|rfl <;> decide +kernel
  have hs (u : K) (he : u ≠ z^9) (hu : 2 < L.rootMultiplicity u) :
      k = 4 ∧ L.rootMultiplicity u = 4 := by
    have hm := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ht.ne).mpr
      (show 0 < L.rootMultiplicity u by omega),rfl⟩
    have : L.rootMultiplicity u ≤ 2 ∨ L.rootMultiplicity u = k :=
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc _ (h.corners ho hz)) _ hm)
    have := Cover.two_orders ht.ne he
    omega
  have h₂ : ∃ v, v ≠ w^2 ∧ ∀ t, t^2 ≠ w^2 →
      (GD.unitLeading (col H)).rootMultiplicity t ≤ 2 ∨
      (k = 4 ∧ (GD.unitLeading (col H)).rootMultiplicity t = 4 ∧ t^2 = v) := by
    rw [hw]
    by_cases hv : ∃ v, v ≠ z^9 ∧ 2 < L.rootMultiplicity v
    · obtain ⟨v,hv,hv'⟩ := hv
      refine ⟨v,hv,fun t he => ?_⟩
      by_cases ht' : t = 0
      · left; rw [ht',h₀]
      rw [ht.order ht']
      rcases le_or_gt (L.rootMultiplicity (t^2)) 2 with hu|hu
      · exact .inl hu
      have hu' := hs _ he hu
      refine .inr ⟨hu'.1,hu'.2,?_⟩
      by_contra hh
      have := three_orders ht.ne hh he hv
      omega
    refine ⟨0,(pow_ne_zero _ h.root_ne).symm,fun t he => .inl ?_⟩
    by_cases ht' : t = 0
    · rw [ht',h₀]
    rw [ht.order ht']
    exact le_of_not_gt (fun hu => hv ⟨_,he,hu⟩)
  have hh : Mother k _ _ _ _ _ := ⟨hd.toFace,hn,h₀,h₁,h₂,
    Cover.scaled (Cover.parity (by decide) h.leading_left.bound) b,
    Cover.scaled (Cover.parity (by decide) h.leading_right.bound) d⟩
  obtain ⟨U,V,hg⟩ := hh.lower (by decide : 1 ≤ 11) hd.table.first
  exact ⟨U,V,J,w,hg⟩

end J2.Orbit360

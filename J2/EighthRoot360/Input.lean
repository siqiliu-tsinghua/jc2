module

public import J2.EighthRoot360.Square
public import J2.Path.Crossing
public import J2.Cover.Full
public import J2.Poles.Translate
public import J2.Poles.Three
public import J2.Residue.Isolate
public import J2.Cluster.Unique

/-! # The unique twelvefold split and the reversed square residue at index twenty-four -/

@[expose] public section
noncomputable section
namespace J2.EighthRoot360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

structure Input (P Q R : Plane K) (f : K[X]) (J a b : K) : Prop
    extends Data 4 5 8 3 16 5 P Q R f J where
  left_ne : a ≠ 0
  right_ne : b ≠ 0
  sep : a ≠ b
  root : f.rootMultiplicity 0 = 12
  one : f.rootMultiplicity a = 2
  two : f.rootMultiplicity b = 2

theorem input (h : Branch P Q H z 72 4 5 56 16 4 1 8 3 12) :
    ∃ U V R : Plane K, ∃ f J a b, Input U V R f J a b := by
  obtain ⟨U,V,R,j,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 56 16 4 1 8 3 12).corners 4 5 = [(0,[12,2])] by
    decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  obtain ⟨t,_,ht⟩ := (Opposite.masses_mem (a := 2) L).mp (by simp [hc.2])
  have hh := h.column_positions ho
  have tn : t ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_eq_zero hh.nz] at ht
    omega
  have tn' : t ≠ z^4 := fun he => by rw [he,hz] at ht; omega
  have hn := pow_ne_zero 4 h.root_ne
  have hd : L.natDegree = 14 := by rw [← Opposite.masses_total,hc.2]; rfl
  refine ⟨_,_,_,_,_, -(z^4), t-z^4,g.translate (z^4),neg_ne_zero.mpr hn,
    sub_ne_zero.mpr tn',fun he => tn (by linear_combination -he),?_,?_,?_⟩
  all_goals rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  · rw [zero_add,hh.order hn,pow_one,hz]
  · rw [neg_add_cancel,hh.order_zero,hd]
  rw [sub_add_cancel,hh.order tn,pow_one,ht]

theorem live_twelve : live 4 5 8 3 2 0 1 12 = [⟨7,11,4,26,1,[1]⟩] := by decide +kernel

namespace Input
variable (h : Input P Q R f J a b)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem shear (hl : 0 < l) (hu : l ≤ 5) (t : K) :
    Input (subst (x K) (shiftY l t) P) (subst (x K) (shiftY l t) Q)
      (subst (x K) (shiftY l t) R) f J a b :=
  ⟨h.toData.shear hl hu t,h.left_ne,h.right_ne,h.sep,h.root,h.one,h.two⟩

omit [CharZero K] [IsAlgClosed K] in
theorem eighth : border P = (X^6*(X-C a)*(X-C b))^8 := by
  have he := three_exact h.monic h.degree h.left_ne h.right_ne h.sep h.root h.one h.two
  rw [h.first,he,mul_pow,mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]

theorem split :
    ∃ (H : Plane K) (L : K[X]), Tie P Q 4 5 12 7 11 ∧ Cut 4 5 8 3 12 7 11 4 26 ∧
      Split P Q H 4 5 12 7 11 ∧ Orbits (GD.unitLeading (col H)) L 11 1 := by
  have hh := h.at_zero h.root (by decide)
  have hp : Parent P 4 8 2 := by
    have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
    simpa only [hc,AlgHom.id_apply] using
      (parent_of_order (D := 8) (by decide) h.monic.ne_zero h.first (dvd_of_eq h.one) 0)
  obtain ⟨H,L,t,c,s,_,ho,_⟩ := unique_split hh hp (by decide +kernel) live_twelve (by decide)
  exact ⟨H,L,t,c,s,ho⟩

theorem nonzero (ht : Table Q (P^2) W (5*16) (64*2) 5) : entry W 24 79 ≠ 0 := by
  intro he
  have hv := (ht.forward 200).isolate_power (i := 24) h.second h.monic h.degree
    (by decide) (by decide) (by decide) (by simp [h.left_ne.symm,h.right_ne.symm,h.sep] :
      ((0:K)::[a,b]).Nodup)
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl
        · rw [h.root]; decide
        · rw [h.one]; decide
        · rw [h.two]; decide)
    (by simp [h.root,h.one,h.two]) (h.source.swap.power 2)
    (by intro z hz; simp at hz; rcases hz with rfl|rfl
        · rw [h.one]; decide
        · rw [h.two]; decide)
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  change Value _ _ _ _ _ (entry W 24 79) at hv
  rw [h.root,he,hc,AlgHom.id_apply,AlgHom.id_apply] at hv
  obtain ⟨H,L,t,c,s,ho⟩ := h.split
  exact residue (h.at_zero h.root (by decide)) t c s ho hv

end Input

end J2.EighthRoot360

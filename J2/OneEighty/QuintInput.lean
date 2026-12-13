module

public import J2.OneEighty.QuintTest
public import J2.Path.Crossing
public import J2.Cover.Orbit
public import J2.Poles.Translate
public import J2.GD.Light
public import J2.Approx.Terminal
public import J2.Approx.Reverse

/-! # A quintuple point and three simple neighbours in the 28/8 column -/

@[expose] public section
noncomputable section
namespace J2.OneEighty.Quint
open Residue Polynomial

variable {K : Type*} [Field K] {P Q H R : Plane K} {f : Polynomial K} {z J : K} {γ : ℕ}

structure Data (γ : ℕ) (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Poles.Data 4 5 4 3 8 γ P Q R f J where
  root : f.rootMultiplicity 0 = 5
  small : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1

theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 36 4 5 28 8 4 1 4 3 5) :
    ∃ U V R : Plane K, ∃ f : Polynomial K, ∃ J : K, Data 5 U V R f J := by
  obtain ⟨U,V,R,j,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 28 8 4 1 4 3 5).corners 4 5 = [(0,[5,1,1])] by
    decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have hn := pow_ne_zero 4 h.root_ne
  have hh := h.column_positions ho
  have ht := hh.order hn
  rw [pow_one,hz] at ht
  have hl (t : K) (h' : t ≠ z^4) : (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 := by
    by_cases he : t = 0
    · subst t
      have := (Cover.positive_zero h).2
      omega
    have ht' := Cover.two_orders g.monic.ne_zero h'
    rw [g.degree,ht] at ht'
    rw [hh.order he,pow_one] at ht' ⊢
    by_contra! hn'
    have hm := (Opposite.masses_mem L).mpr
      ⟨t,(GD.root_mem hh.ne).mpr (Nat.zero_lt_of_lt hn'),rfl⟩
    rw [hc.2] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  refine ⟨_,_,_,_,_,g.translate (z^4),?_,?_⟩
  · rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C];simp),eval_add,eval_X,eval_C,zero_add,ht]
  · intro t h'
    rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C];simp),eval_add,eval_X,eval_C]
    exact hl _ (by simpa using h')

namespace Data
variable (h : Data γ P Q R f J)
include h

theorem shear {l : ℕ} (hl : 0 < l) (hu : l ≤ γ) (a : K) :
    Data γ (subst (x K) (shiftY l a) P) (subst (x K) (shiftY l a) Q)
      (subst (x K) (shiftY l a) R) f J :=
  ⟨h.toData.shear hl hu a,h.root,h.small⟩

variable [CharZero K] [IsAlgClosed K]

theorem tie : Tie P Q 4 5 5 3 4 := by
  have ht := h.at_zero h.root (by decide)
  obtain ⟨_,_,path,_,t⟩ := ht.forced (by decide +kernel)
    (by decide : Nat.Coprime 3 4) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial ht (by decide)
  exact t

theorem form : ∃ u L : K, u ≠ 0 ∧ L ≠ 0 ∧
    EndForm 4 5 5 4 (initialCol P 3 4 20) (initialCol Q 3 4 25) u L := by
  obtain ⟨G,hg,hg'⟩ := order_factor h.monic.ne_zero 0
  rw [h.root] at hg
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  have path : Shifts 4 5 3 5 (center 0 P) (center 0 Q) P Q := by rw [hc]; exact .refl
  refine ⟨_,_,hg',?_,h.tie.endForm (h.at_zero h.root (by decide)) path h.first h.second (h.centered 0)
    hg (d := 1) rfl (by decide) rfl⟩
  norm_num [h.jn]

end Data
end J2.OneEighty.Quint

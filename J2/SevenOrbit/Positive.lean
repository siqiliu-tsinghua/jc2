module

public import J2.SevenOrbit.Orbit

/-! # The positive end contributes at most 11816 in the eighth-root parameter -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Pivot

variable {K L : Type*} [Field K] [Field L] {P Q H R U V : Plane K} {z J w α β : K} {f : Polynomial K}
variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L] {S : Finset K}

theorem Fan.value (g : Fan U V S) (hj : J ≠ 0)
    (he : localJac 8 12 U V = MvPolynomial.C J*x K^17) (h : Point K L) :
    h.AtMost 1142 (h.total 2 U V) := by
  have hs := h.separate_local (by decide : 0 < 2) he hj
  refine h.uniform (u := 14) (by decide) g.degree (by decide) hs S g.count (by decide)
    g.order (A := 260) ?_
  intro z hz
  have ht := g.tie z hz
  have hp : Bound (inward 1 2) (center z U) (-14) := ht.first
  have hq : Bound (inward 1 2) (center z V) (-21) := ht.second
  have hx := move_source (a := 1) (b := 2) (m := 14) (n := 21) hp hq he
    (E' := 2) (D' := 3) (j := 0) rfl rfl rfl
  have h₀ : (2:ℕ)*(J:K) ≠ 0 := mul_ne_zero (by norm_num) hj
  have hsep := h.separate_local (by decide : 0 < 1) hx h₀
  exact h.terminal (i := 1) (a := 1) (b := 2) (m := 14) (n := 21) (j := 20)
    (by decide) (by decide) (by decide) hp hq (g.order z hz) (by decide) rfl rfl hsep

namespace High

variable (g : High P Q f z J)
include g

omit [CharZero K] [IsAlgClosed K] in
theorem order₀ : (border P).rootMultiplicity 0 = 8 := by
  rw [g.first,order_pow g.monic.ne_zero,g.origin]

omit [CharZero K] [IsAlgClosed K] in
theorem order : (border P).rootMultiplicity z = 56 := by
  rw [g.first,order_pow g.monic.ne_zero,g.heavy]

omit [CharZero K] [IsAlgClosed K] in
theorem width : (border P).natDegree = 64 := by
  rw [g.first,natDegree_pow,g.degree]

theorem value_zero (h : Point K L) : h.AtMost 1232 (h.single 8 P Q 0) := by
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  have hp : Bound (inward 2 1) (center 0 P) (-16) := by rw [hc]; exact g.leftBound
  have hq : Bound (inward 2 1) (center 0 Q) (-24) := by rw [hc]; exact g.rightBound
  have he := move_source (a := 2) (b := 1) (m := 16) (n := 24) hp hq g.equation
    (E' := 0) (D' := 0) (j := 1) rfl rfl rfl
  have ht := Pivot.ordinary (n := 0) he
  have hj : -((1:ℕ)*(J:K)) ≠ 0 := by simpa using g.jn
  exact h.terminal (i := 8) (a := 2) (b := 1) (m := 16) (n := 24) (j := 22)
    (by decide) (by decide) (by decide) hp hq g.order₀ (by decide) rfl rfl
    (h.separate_jac (by decide : 0 < 8) ht hj)

theorem value_heavy (h : Point K L) : h.AtMost 10272 (h.single 8 P Q z) := by
  obtain ⟨hp,hq,S,hs⟩ := g.opening
  have he := move_source (a := 1) (b := 4) (m := 56) (n := 84) hp hq g.equation
    (E' := 8) (D' := 12) (j := 17) rfl rfl rfl
  have hj : (4:ℕ)*(J:K) ≠ 0 := mul_ne_zero (by norm_num) g.jn
  have hw := hs.value hj he h
  exact h.transfer (i := 2) (a := 1) (b := 4) (m := 56) (n := 84) (j := 83)
    (by decide) (by decide) (by decide) hp hq g.order (by decide) rfl rfl
    hw

set_option maxRecDepth 4096 in
theorem positive (h : Point K L) : h.AtMost 11816 (h.cross (h.e^8) P Q) := by
  have hs := h.separate_local (by decide : 0 < 8) g.equation g.jn
  have ht := h.pair (i := 8) (by decide) g.width (by decide) hs g.nz.symm
    g.order₀ g.order (by decide) (by decide) (g.value_zero h) (g.value_heavy h)
  rw [← h.total_cross (by decide : 0 < 8) (base_nz g.width (by decide))
    ((h.top (m := 63) g.unit _).1.trans (base_degree g.width).symm)]
  exact ht

end High

end J2.SevenOrbit

module

public import J2.OneFortyFour.Eight
public import J2.Poles.Bridge

/-! # The group of eighteen roots and the common integral change of variables -/

@[expose] public section
noncomputable section
namespace J2.OneFortyFour
open Residue

variable {K : Type*} [Field K] {P Q R B S : Plane K} {J : K} {a : ℕ}

def child (n : ℕ) (P : Plane K) := reindex (inward 1 1) (-(n:ℤ)) 1 P

structure Stage (P Q R : Plane K) (J : K) : Prop where
  table : Table P Q R 24 36 5
  first : Starts P 18
  second : Starts Q 27
  jn : J ≠ 0
  eqn : localJac 24 36 P Q = MvPolynomial.C J*x K^57

theorem ofBridge (h : Poles.Bridge 9 P Q R J) : Stage P Q R J :=
  ⟨h.table,h.first,h.second,h.jn,h.eqn⟩

namespace Stage
variable (h : Stage P Q R J)
include h

theorem bridge : Poles.Bridge 9 P Q R J :=
  ⟨by decide,h.table,h.first,h.second,h.jn,h.eqn⟩

theorem source : Source P Q 24 36 3 := ⟨J,by norm_num; exact h.eqn⟩

theorem ord : (border P).rootMultiplicity 0 = 18 := by rw [row_order_zero,h.first.ord]

theorem chart : Chart P Q 2 3 12 3 9 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    h.first,h.second,J,h.jn,by norm_num; exact h.eqn⟩

open MvPolynomial in
theorem shift (z : K) (ha : 0 < a) (hb : a ≤ 5) :
    Stage (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q)
      (subst (x K) (shiftY a z) R) J :=
  ofBridge (h.bridge.shift z ha hb)

theorem equation (hp : Bound (inward 1 1) P (-18)) (hq : Bound (inward 1 1) Q (-27)) :
    localJac 6 9 (child 18 P) (child 27 Q) = MvPolynomial.C J*x K^13 :=
  h.bridge.equation hp hq

variable [CharZero K] [IsAlgClosed K]

theorem guide (hp : Level (dir 1 1) P 24) : Level (dir 1 1) Q 36 := h.bridge.guide hp

open Polynomial in
theorem focus (hr : entry R 13 23 = 0) :
    ∃ B V, Piece P Q B V 18 75 ∧ border B = X^18 ∧ entry V 13 17 = 0 := by
  exact h.bridge.focus hr

theorem zoom (hp : Bound (inward 1 1) P (-18)) (hq : Bound (inward 1 1) Q (-27))
    (hr : entry R 13 23 = 0) :
    ∃ B V, Piece (child 18 P) (child 27 Q) B V 18 30 ∧ entry V 3 17 = 0 := by
  exact h.bridge.zoom hp hq hr

theorem lower (hr : entry R 13 23 ≠ 0)
    (A : Plane K → Plane K → Prop) (base : A P Q)
    (step : ∀ {U V : Plane K} {i : ℕ} (z : K), 1 < i → i ≤ 5 → A U V →
      A (subst (x K) (shiftY i z) U) (subst (x K) (shiftY i z) V)) :
    ∃ U V S, Stage U V S J ∧ A U V ∧ Level (dir 1 1) U 24 ∧ Level (dir 1 1) V 36 := by
  obtain ⟨U,V,S,g,ha,hb,hc⟩ := h.bridge.lower hr A base step
  exact ⟨U,V,S,ofBridge g,ha,hb,hc⟩

end Stage
end J2.OneFortyFour

module

public import J2.TwoFifty.Fifth.Angle
public import J2.TwoFifty.Fifth.Normalize
public import J2.Fold.Reduction

/-! # The three finite systems at the octuple column -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Fold

/-- The first two tests use different moments. Once layers one through
three vanish, only the common fifth root is needed in layer six. -/
inductive Stage where
  | plain
  | split
  | last
  deriving DecidableEq

def Stage.limit : Stage → ℕ
  | .plain => 4
  | .split => 3
  | .last => 6

abbrev Board (K : Type*) := ℕ → Series K

/-- Channels 4 and 10 are the original pair. Channels 1, 2 and 8 hold
powers 1/10, 1/5 and 2/5 of the second output with a factor of Y^4. -/
def power (r : ℕ) := if r = 8 then 4 else r
def height (r : ℕ) := if r = 4 ∨ r = 10 then 4*r else 4*power r+4

abbrev Root (s : Stage) (r : ℕ) :=
  r = 2 ∨ (r = 1 ∧ s = .plain) ∨ (r = 8 ∧ s = .split)

abbrev Used (s : Stage) (r : ℕ) := r = 4 ∨ r = 10 ∨ Root s r

def cell (s : Stage) (r k m : ℕ) : Bool :=
  decide (Used s r ∧ k ≤ 9 ∧ m ≤ 6*k ∧ 5*k ≤ height r+m ∧
    (r = 4 ∨ r = 10 ∨ 6*k < precision (power r)+m) ∧ (s = .plain → k ≤ power r) ∧
    ¬(r = 4 ∧ k = 4 ∧ m = 4) ∧ ¬(r = 10 ∧ k = 2 ∧ m = 2) ∧
    ¬(r = 10 ∧ k = 6 ∧ m = 6) ∧ ¬(r = 2 ∧ k = 3 ∧ m = 6) ∧
    (s = .split → ¬(r = 2 ∧ k = 2 ∧ m = 1) ∧ ¬(r = 8 ∧ k = 4 ∧ m = 3)) ∧
    (s = .last → m = 0 ∨ m = 6))

variable {K : Type*} [Field K] {s : Stage} {T : Board K} {r k m l : ℕ}

theorem cell_spec : cell s r k m = true ↔
    Used s r ∧ k ≤ 9 ∧ m ≤ 6*k ∧ 5*k ≤ height r+m ∧
    (r = 4 ∨ r = 10 ∨ 6*k < precision (power r)+m) ∧ (s = .plain → k ≤ power r) ∧
    ¬(r = 4 ∧ k = 4 ∧ m = 4) ∧ ¬(r = 10 ∧ k = 2 ∧ m = 2) ∧
    ¬(r = 10 ∧ k = 6 ∧ m = 6) ∧ ¬(r = 2 ∧ k = 3 ∧ m = 6) ∧
    (s = .split → ¬(r = 2 ∧ k = 2 ∧ m = 1) ∧ ¬(r = 8 ∧ k = 4 ∧ m = 3)) ∧
    (s = .last → m = 0 ∨ m = 6) := decide_eq_true_iff

structure Rows (s : Stage) (l : ℕ) (T : Board K) : Prop where
  sparse : ∀ r k m, m ≤ l → T r k m ≠ 0 → cell s r k m = true
  jac : ∀ k m, m ≤ l → (k ≠ 11 ∨ m ≠ 0) →
    Fold.row (T 4) (T 10) (coeffs (jacWeight 4 10)) k m = 0
  moment : ∀ r, Root s r → ∀ k m, m ≤ l → 6*k < precision (power r)+m →
    Fold.row (T r) (T 10) (coeffs (logWeight 10 (power r))) k m = 0

structure Sheet (s : Stage) (l : ℕ) (T : Board K) extends Rows s l T where
  base : ∀ r, Used s r → T r 0 0 = 1
  lead : T 4 3 0 ≠ 0

structure Actual (s : Stage) (T : Board K) extends Sheet s s.limit T where
  alive : ∃ r k m, 0 < m ∧ m ≤ s.limit ∧ T r k m ≠ 0

theorem Sheet.angle (h : Sheet s l T) : Angle (T 4) (T 10) := by
  refine ⟨⟨h.base _ (.inl rfl),h.base _ (.inr (.inl rfl)),fun j hj =>
    h.jac j 0 (by omega) (.inl (by omega))⟩,?_,?_,h.lead⟩
  all_goals
    intro i hi
    by_contra hn
    have hh := cell_spec.mp (h.sparse _ _ _ (by omega) hn)
    norm_num [height] at hh
    omega

def stretch (b d : K) (T : Board K) : Board K := fun r => scale 1 b d (T r)

theorem Rows.stretch (h : Rows s l T) (b d : K) : Rows s l (Fifth.stretch b d T) := by
  refine ⟨fun r k m hm ht => h.sparse r k m hm (by intro he; simp [Fifth.stretch,scale,he] at ht),
    fun k m hm hn => ?_,fun r hr k m hm ht => ?_⟩
  · unfold Fifth.stretch; rw [scaled,h.jac k m hm hn,zero_mul]
  · unfold Fifth.stretch; rw [scaled,h.moment r hr k m hm ht,zero_mul]

theorem Actual.normalize [CharZero K] (h : Actual s T) :
    ∃ U : Board K, Actual s U ∧ U 4 1 0 = 1 := by
  have hn := h.angle.nonzero
  obtain ⟨r,k,m,hm,hl,hr⟩ := h.alive
  refine ⟨stretch (T 4 1 0)⁻¹ 1 T,⟨⟨h.stretch _ _,?_,?_⟩,r,k,m,hm,hl,?_⟩,?_⟩
  · intro i hi
    simp [stretch,scale,h.base i hi]
  · simp [stretch,scale,h.lead,hn]
  · simp [stretch,scale,hr,hn]
  · simp [stretch,scale,hn]

end J2.TwoFifty.Fifth

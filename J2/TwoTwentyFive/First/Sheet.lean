module

public import J2.TwoTwentyFive.First.Angle
public import J2.Fold.Reduction
public import J2.TwoTwentyFive.First.Normalize

/-! # A finite table of six layers with the first two lifted powers -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive.Full
open Fold

abbrev Board (K : Type*) := ℕ → Series K

def make {K : Type*} [Field K] (E F H I : Series K) : Board K
  | 1 => H
  | 2 => I
  | 5 => E
  | 9 => F
  | _ => fun _ _ => 0

def height (r : ℕ) := if r ≤ 2 then 4*r+4 else 4*r

def cell (r k m : ℕ) : Bool :=
  [1,2,5,9].contains r && decide (k ≤ r ∧ m ≤ 6*k ∧ 5*k ≤ height r+m) &&
    !(r == 5 && k == 5 && m == 5) && !(r == 9 && k == 4 && m == 4)

variable {K : Type*} [Field K] {T : Board K} {r k m : ℕ}

structure Rows (T : Board K) : Prop where
  sparse : ∀ r k m, m ≤ 6 → T r k m ≠ 0 → cell r k m = true
  jac : ∀ k m, m ≤ 6 → (k ≠ 11 ∨ m ≠ 0) →
    Fold.row (T 5) (T 9) (coeffs (jacWeight 5 9)) k m = 0
  moment : ∀ n, n = 1 ∨ n = 2 → ∀ k m, m ≤ 6 → 6*k < 5*n+5+m →
    Fold.row (T n) (T 9) (coeffs (logWeight 9 n)) k m = 0

structure Actual (T : Board K) : Prop extends Rows T where
  base : ∀ r ∈ [1,2,5,9], T r 0 0 = 1
  end_ne : T 5 4 0 ≠ 0
  sixth : T 5 1 6 ≠ 0

theorem cell_spec : cell r k m = true ↔ (r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 9) ∧
    k ≤ r ∧ m ≤ 6*k ∧ 5*k ≤ height r+m ∧
    ¬(r = 5 ∧ k = 5 ∧ m = 5) ∧ ¬(r = 9 ∧ k = 4 ∧ m = 4) := by
  simp only [cell,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',Bool.and_eq_false_imp,beq_iff_eq,beq_eq_false_iff_ne]
  tauto

theorem Actual.angle (h : Actual T) : Angle (T 5) (T 9) := by
  refine ⟨⟨h.base _ (by decide),h.base _ (by decide),fun j hj =>
      h.jac j 0 (by decide) (.inl (by omega))⟩,?_,?_,h.end_ne⟩
  all_goals
    intro i hi
    by_contra hn
    have hh := cell_spec.mp (h.sparse _ _ _ (by decide) hn)
    norm_num [height] at hh
    omega

def stretch (b d : K) (T : Board K) : Board K := fun r => scale 1 b d (T r)

theorem Rows.stretch (h : Rows T) (b d : K) : Rows (Full.stretch b d T) := by
  refine ⟨fun r k m hm ht => h.sparse r k m hm (by intro he; simp [Full.stretch,scale,he] at ht),
    fun k m hm hn => ?_,fun n hn k m hm ht => ?_⟩
  · unfold Full.stretch; rw [scaled,h.jac k m hm hn,zero_mul]
  · unfold Full.stretch; rw [scaled,h.moment n hn k m hm ht,zero_mul]

theorem normalize {T : Board K} [CharZero K] (h : Actual T) :
    ∃ U : Board K, Actual U ∧ U 5 1 0 = 1 := by
  have hn := h.angle.nonzero
  refine ⟨stretch (T 5 1 0)⁻¹ 1 T,⟨h.stretch _ _,?_,?_,?_⟩,?_⟩
  · intro r hr
    simp [stretch,scale,h.base r hr]
  · simp [stretch,scale,h.end_ne,hn]
  · simp [stretch,scale,h.sixth,hn]
  · simp [stretch,scale,hn]

end J2.TwoTwentyFive.Full

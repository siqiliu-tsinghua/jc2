module

public import J2.TwoTwenty.Verify.Arithmetic

/-! # Certificates for eliminating all projective coordinates -/

@[expose] public section
namespace J2.TwoTwenty.Verify
open Check.Packed

abbrev Proof := Multipliers × List Multipliers

def force (ps : List Expr) (target : Expr) (c : Multipliers) :=
  vanish 31 (merge target (combine ps c))

def rest (ps : List Expr) (d : Word) : List ℕ → List Multipliers → Bool
  | [], [] => true
  | i::js, c::cs => force ps [(i,d)] c && rest ps d js cs
  | _, _ => false

/-- The first certificate kills a power of m. Then my = u² kills u.
The remaining equations are linear combinations of the original rows and m,u. -/
def clears (ps : List Expr) (n : ℕ) (d : Word) (js : List ℕ) (c : Proof) :=
  force ps (variableAt (3^n)) c.1 &&
    rest (ps++[variableAt 3,variableAt 5]) d js c.2

variable {E : Type*} [Field E] [CharP E 31] {σ : ℕ → E} {x y : E}
  {d : Word} {r : Expr} {ps : List Expr} {cs : List Multipliers} {js : List ℕ}

theorem force_zero (h : Relations σ 2 ps) (ht : Represents σ r x)
    {c : Multipliers} (hc : force ps r c = true) : x = 0 := by
  have he := ht.add (g := (show Represents σ (combine ps c) 0 from h.combine c))
  exact (add_zero x).symm.trans (he.vanishes hc)

theorem rest_zero (h : Relations σ 2 ps) (hd : Encodes (Check.value σ 2) d y)
    (hy : y ≠ 0) (hc : rest ps d js cs = true) :
    ∀ j ∈ js, Check.value σ j = 0 := by
  induction js generalizing cs with
  | nil => simp
  | cons i js ih =>
    cases cs with
    | nil => simp [rest] at hc
    | cons c cs =>
      rw [rest,Bool.and_eq_true] at hc
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (mul_eq_zero.mp (force_zero h (Means.atom _ hd) hc.1)).resolve_right hy
      exact ih hc.2 j hj

theorem clears_zero (h : Relations σ 2 ps)
    (hs : Check.value σ 3 = 0 → Check.value σ 5 = 0)
    (hd : Encodes (Check.value σ 2) d y) (hy : y ≠ 0) {n : ℕ} {c : Proof}
    (hc : clears ps n d js c = true) :
    ∀ j ∈ 3::5::js, Check.value σ j = 0 := by
  rw [clears,Bool.and_eq_true] at hc
  have hm := force_zero h (Represents.atom σ _) hc.1
  rw [Check.value_pow] at hm
  have hm' := eq_zero_of_pow_eq_zero hm
  have hu := hs hm'
  have hr : Relations σ 2 (ps++[variableAt 3,variableAt 5]) := by
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · rw [← hm']; exact Represents.atom ..
    rw [← hu]; exact Represents.atom ..
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact hm'
  rcases List.mem_cons.mp hj with rfl|hj
  · exact hu
  exact rest_zero hr hd hy hc.2 j hj

end J2.TwoTwenty.Verify

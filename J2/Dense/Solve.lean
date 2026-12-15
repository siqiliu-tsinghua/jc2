module

public import J2.Dense.Term

/-! # Checking linear consequences of a list of polynomial constraints -/

@[expose] public section
noncomputable section
namespace J2.Dense

namespace Term

variable {K : Type*} [Field K] {r : Rules} {e : Env K} {fs gs : List Term}

def Holds (e : Env K) (fs : List Term) : Prop := ∀ f ∈ fs, eval e f = 0

theorem holds_nil (e : Env K) : Holds e [] := by simp [Holds]

@[simp] theorem holds_cons {f : Term} :
    Holds e (f::fs) ↔ eval e f = 0 ∧ Holds e fs := by simp [Holds]

@[simp] theorem holds_append :
    Holds e (fs++gs) ↔ Holds e fs ∧ Holds e gs := by simp [Holds,or_imp,forall_and]

def block (n : ℕ) (f : ℕ → Term) : List Term := (List.range n).map f

@[simp] theorem holds_block {n : ℕ} {f : ℕ → Term} :
    Holds e (block n f) ↔ ∀ i < n, eval e (f i) = 0 := by simp [Holds,block]

def dot : List Term → List ℕ → Term
  | [], _ | _::_, [] => 0
  | f::s, a::l => if a = 0 then dot s l else lit a*f+dot s l

theorem Holds.dot_eq (h : Holds e fs) (l : List ℕ) : eval e (dot fs l) = 0 := by
  induction fs generalizing l with
  | nil => rw [dot,eval_ofNat,Nat.cast_zero]
  | cons f s ih =>
    rw [holds_cons] at h
    cases l with
    | nil => rw [dot,eval_ofNat,Nat.cast_zero]
    | cons a l =>
      rw [dot]
      split <;> simp [ih h.2,h.1]

def check (r : Rules) (fs : List Term) : List Term → List (List ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | g::gs, l::ls => (g-dot fs l).test r && check r fs gs ls

variable [CharP K r.prime]

theorem Holds.solve (h : Holds e fs) (hr : r.Valid e.x) {ls : List (List ℕ)}
    (hc : check r fs gs ls = true) : Holds e gs := by
  induction gs generalizing ls with
  | nil => exact holds_nil e
  | cons g gs ih =>
    cases ls with
    | nil => simp [check] at hc
    | cons l ls =>
      rw [check,Bool.and_eq_true] at hc
      rw [holds_cons]
      refine ⟨?_,ih hc.2⟩
      simpa only [eval_sub,h.dot_eq,sub_zero] using verified e hr hc.1

theorem Holds.cert (hr : r.Valid e.x) (hc : gs.all (fun g => g.test r) = true) :
    Holds e gs := fun g hg => verified e hr (List.all_eq_true.mp hc g hg)

end Term

end J2.Dense

module

public import J2.TwoFiftyFive.Triple.Chart

/-! # Checking every reduction and both remainders of a residue system -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial

open Check

structure Data where
  m : Profile
  steps : List Step
  source : Check.Sum
  clockRows : List (ℕ × Check.Sum)
  q₁ : List Check.Sum
  r₁ : List Check.Sum
  q₂ : List Check.Sum
  r₂ : List Check.Sum
  minors : List (ℕ × ℕ × Check.Sum)
  prime : ℕ := 11

namespace Data

def polys (w : Data) :=
  w.clockRows.map Prod.snd ++ w.minors.map (fun a => a.2.2)

def checkClock (w : Data) :=
  let p := rows w.m (facts w.steps)
  modZero w.prime (minus w.source (p 0)) && w.clockRows.all (fun a =>
    0 < a.1 && modZero w.prime (minus a.2 (p a.1)))

def checkLeft (w : Data) :=
  let db := facts w.steps
  Series.division w.prime w.m.n (2*w.m.g) (block db 0 w.m.n true)
    ((block db 24 w.m.g false).pow 2) w.q₁ w.r₁

def checkRight (w : Data) :=
  let db := facts w.steps
  Series.division w.prime w.m.n ((if w.m.linear then 7 else 0)+4*w.m.d+w.m.l)
    (block db 0 w.m.n true)
    ((((axis w.m.linear).pow 7).prod ((block db 8 w.m.d false).pow 4)).prod
      (block db 16 w.m.l false)) w.q₂ w.r₂

def checkMinors (w : Data) :=
  let a := Series.table w.r₁
  let b := Series.table w.r₂
  w.minors.all fun z => modZero w.prime (minus z.2.2
    (minus (mul (a z.1) (b z.2.1)) (mul (a z.2.1) (b z.1))))

structure Valid (w : Data) : Prop where
  small : w.m.small = true
  subst : triangular w.prime w.m w.steps = true
  clock : w.checkClock = true
  left : w.checkLeft = true
  right : w.checkRight = true
  minors : w.checkMinors = true

end Data

variable {F : Type*} [Field F] {T D L G : Polynomial F}
  {r u c : F} {w : Data} [CharP F w.prime]

structure Derived (σ : ℕ → F) (w : Data) : Prop where
  source : Check.eval σ w.source ≠ 0
  eqs : Zeroes σ w.polys

theorem Data.Valid.derive (v : w.Valid)
    (h : System w.m.n w.m.d w.m.l w.m.g w.m.linear T D L G r u c) :
    Derived (env T D L G r) w := by
  let σ := env T D L G r
  have b := h.checked v.small v.subst
  have hw := b.clock
  have hc := v.clock
  rw [Data.checkClock,Bool.and_eq_true] at hc
  have hn : 0 < w.m.n := by
    have he := v.small
    simp only [Profile.small,Bool.and_eq_true,decide_eq_true_eq] at he
    exact he.1.1.1.1
  refine ⟨?_,Zeroes.append ?_ ?_⟩
  · have he := eval_modZero (σ := σ) hc.1
    rw [eval_minus,hw 0,h.eqn,coeff_C,ite_eq_left rfl,sub_eq_zero] at he
    exact he ▸ h.source
  · intro q hq
    obtain ⟨⟨i,q⟩,hi,rfl⟩ := List.mem_map.mp hq
    have he := List.all_eq_true.mp hc.2 _ hi
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    have hz := eval_modZero (σ := σ) he.2
    rw [eval_minus,hw i,h.eqn,coeff_C,ite_eq_right he.1.ne',sub_zero] at hz
    exact hz
  obtain ⟨ha,la⟩ := b.t.division (b.g.pow 2) h.dt.le
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h.dg.le)) v.left
  have hline : (line r w.m.linear ^ 7).natDegree ≤ if w.m.linear then 7 else 0 := by
    cases he : w.m.linear <;> simp [line,natDegree_pow]
  have hv := (((models_axis T D L G r w.m.linear).pow 7).prod (b.d.pow 4)).prod b.l
  obtain ⟨hb,lb⟩ := b.t.division hv h.dt.le (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add hline
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h.dd.le)))) h.dl.le)) v.right
  intro q hq
  obtain ⟨⟨i,j,q⟩,hi,rfl⟩ := List.mem_map.mp hq
  have he := eval_modZero (σ := σ) (List.all_eq_true.mp v.minors _ hi)
  have hp := h.proportional ha hb (realize_lt σ hn la) (realize_lt σ hn lb) i j
  rw [eval_minus,eval_minus,Check.eval_mul,Check.eval_mul,
    ModelsCoeffs.table,ModelsCoeffs.table,ModelsCoeffs.table,ModelsCoeffs.table,hp,sub_zero] at he
  exact he

/-- Multiply a proposed consequence by powers of the nonzero source. -/
def saturate (f x : Check.Sum) : ℕ → Check.Sum
  | 0 => x
  | k+1 => mul f (saturate f x k)

omit [CharP F w.prime] in
theorem Derived.cancel {σ : ℕ → F} (h : Derived σ w) (f : Check.Sum) (k : ℕ)
    (hz : Check.eval σ (saturate w.source f k) = 0) : Check.eval σ f = 0 := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [saturate,Check.eval_mul] at hz
    exact ih ((mul_eq_zero.mp hz).resolve_left h.source)

theorem Derived.consequence {σ : ℕ → F} (h : Derived σ w) (f : Check.Sum) (k : ℕ)
    (gs : Groups) (he : modChunk w.prime w.polys gs (saturate w.source f k) = true) :
    Check.eval σ f = 0 :=
  h.cancel f k (h.eqs.chunk he)

theorem Derived.vanish {σ : ℕ → F} (h : Derived σ w) (i k : ℕ)
    (gs : Groups) (he : modChunk w.prime w.polys gs (saturate w.source (atom i) k) = true) :
    value σ (label i) = 0 := by
  simpa [atom,Check.eval] using h.consequence (atom i) k gs he

theorem Derived.impossible {σ : ℕ → F} (h : Derived σ w) (k : ℕ)
    (gs : Groups) (he : modChunk w.prime w.polys gs (saturate w.source [(1,1)] k) = true) :
    False := by
  simpa [Check.eval,value_one] using h.consequence [(1,1)] k gs he

end J2.TwoFiftyFive.Triple

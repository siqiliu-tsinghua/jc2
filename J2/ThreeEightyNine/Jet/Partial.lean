module

public import J2.ThreeEightyNine.Jet.Eliminate

/-! # Chaining partial sums of the exceptional identity -/

@[expose] public section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother Check.Wide

variable {K : Type*} [Field K] [CharP K 1789] {σ : ℕ → K} {t u v z : K}
  {a b c : Expr} {r : Rules} {n : ℕ}
variable {g : Block}

def Block.advance (g : Block) (prev : Codes) (l : Table) (e : Expr) :=
  validEq g.rw.rules (merge (load prev) (combination l g.equations)) e

theorem ZeroRows.step {prev : Codes} {l : Table} {s : Codes}
    (h : ZeroRows g σ t) (hp : Means σ t (load prev) 0)
    (ht : g.advance prev l (load s) = true) : Means σ t (load s) 0 := by
  obtain ⟨v,hv⟩ := load_ok σ t s
  have he := by_check h.rules (hp.add (combo_zero h.rows l)) hv ht
  rw [zero_add] at he
  rw [he]
  exact hv

theorem ZeroRows.finish {prev : Codes} {l : Table} {s : Codes}
    (h : ZeroRows g σ t) (hp : Means σ t (load prev) 0)
    (ht : g.advance prev l (merge (num 1) (mul extraE (load s))) = true)
    (hm : (t+6)*(t+717) = 0) : False := by
  obtain ⟨u,hu⟩ := load_ok σ t s
  have he := by_check h.rules (hp.add (combo_zero h.rows l))
    ((Means.num σ t 1).add ((extra_ok σ t).prod hu)) ht
  simp [hm] at he

theorem ZeroRows.exception {l : Table} (h : ZeroRows g σ t)
    (ht : g.test l (mul targetE extraE) = true) (hn : disc t ≠ 0) :
    (t+6)*(t+717) = 0 :=
  (mul_eq_zero.mp (h.consequence l ((target_ok σ t).prod (extra_ok σ t)) ht)).resolve_left
    (target_ne hn)

end J2.ThreeEightyNine.Jet

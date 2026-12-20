module

public import J2.ThreeEightyNine.Jet.Block

/-! # Elimination in the mixed cases and at the two exceptional values -/

@[expose] public section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother Check.Wide

def targetE := mul (powE arg 17) (powE (subE (powE arg 4) (num 1)) 14)
def extraE := mul (merge arg (num 6)) (merge arg (num 717))

def Block.test (g : Block) (l : Table) (e : Expr) :=
  validEq g.rw.rules (combination l g.equations) e

variable {K : Type*} [Field K] [CharP K 1789] {σ : ℕ → K} {t u v z : K}
  {a b c : Expr} {r : Rules} {n : ℕ}
variable {L W : K[X]} {g : Block} {m : ℕ} {y w : K}

theorem target_ok (σ : ℕ → K) (t : K) : Means σ t targetE (t^17*(t^4-1)^14) := by
  simpa [targetE] using (pow_ok (Means.arg σ t) 17).prod
    (pow_ok (sub_ok (pow_ok (Means.arg σ t) 4) (Means.num σ t 1)) 14)

omit [CharP K 1789] in
theorem extra_ok (σ : ℕ → K) (t : K) : Means σ t extraE ((t+6)*(t+717)) := by
  simpa [extraE] using ((Means.arg σ t).add (Means.num σ t 6)).prod
    ((Means.arg σ t).add (Means.num σ t 717))

omit [CharP K 1789] in
theorem target_ne (h : disc t ≠ 0) : t^17*(t^4-1)^14 ≠ 0 := by
  obtain ⟨hl,hr,hv⟩ := legs h
  have ht : t ≠ 0 := fun he => hr (by rw [he]; simp [arm])
  rw [show t^4-1 = -(leg t*den t) by unfold leg den; ring]
  exact mul_ne_zero (pow_ne_zero 17 ht) (pow_ne_zero 14 (neg_ne_zero.mpr (mul_ne_zero hl hv)))

theorem exclude {l : Table} (hg : g.good m = true) (ht : g.test l targetE = true)
    (h : Input (m:K) t y z w L W) : False := by
  obtain ⟨σ,hs⟩ := Block.vanish hg h
  exact target_ne h.sep (hs.consequence l (target_ok σ t) ht)

theorem exclude_extra {l k : Table} {s : Codes} (hg : g.good m = true)
    (ht : g.test l (mul targetE extraE) = true)
    (hk : g.test k (merge (num 1) (mul extraE (load s))) = true)
    (h : Input (m:K) t y z w L W) : False := by
  obtain ⟨σ,hs⟩ := Block.vanish hg h
  obtain ⟨u,hu⟩ := load_ok σ t s
  have hm := (mul_eq_zero.mp (hs.consequence l
    ((target_ok σ t).prod (extra_ok σ t)) ht)).resolve_left (target_ne h.sep)
  have hf := hs.consequence k ((Means.num σ t 1).add ((extra_ok σ t).prod hu)) hk
  simp [hm] at hf

end J2.ThreeEightyNine.Jet

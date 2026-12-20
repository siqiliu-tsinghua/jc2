module

public import J2.Sixfold392.Cells

/-! # Each allowed summand preserves the two orders -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

def extra (i : ℕ) := i = 19 ∨ i = 23
instance (i : ℕ) : Decidable (extra i) := by unfold extra; infer_instance

def localCost (s : Cell) : ℕ := if s.odd then (if extra s.i then 19 else 15) else 0
def totalCost (s : Cell) : ℕ := if s.odd then (if extra s.i then 3 else 2) else 0

theorem costs (he : e = 6 ∨ e = 7) {s : Cell} (h : s ∈ cells e) :
    19*e ≤ 5*s.i+localCost s+19*s.j ∧ 19*e ≤ 6*s.i+19*s.j ∧
    s.i+totalCost s+4*s.j ≤ 4*e := by
  have hc : ∀ e ∈ [6,7], ∀ s ∈ cells e,
      19*e ≤ 5*s.i+localCost s+19*s.j ∧ 19*e ≤ 6*s.i+19*s.j ∧
      s.i+totalCost s+4*s.j ≤ 4*e := by decide +kernel
  exact hc e (by simpa using he) s h

theorem costs_part (hv : Band V 1 d a b c) (s : Cell) :
    Bound (inward 19 5) (south d (part V d s)) (-(s.j*19+(localCost s:ℤ))) ∧
    Bound (inward 19 6) (stem a b c d (part V d s)) (-(s.j*19:ℤ)) ∧
    Bound (dir 1 2) (part V d s) (s.j*4+(totalCost s:ℤ)) := by
  have ht := hv.pow s.j
  by_cases ho : s.odd = true
  · have hh : Bound (inward 19 5) (south d (liftY s.i d)) (-(localCost s:ℤ)) ∧
        Bound (dir 1 2) (liftY s.i d) (totalCost s:ℤ) := by
      by_cases he : extra s.i
      · unfold extra at he
        simp only [localCost,totalCost,extra,ho,he,liftY,ite_true,south,map_add,map_pow,
          map_mul,subst_y,subst_C,subst_x,sub_add_cancel]
        exact ⟨(bound_y _ _).mono (by decide), ((bound_y _ _).mono (by decide)).add
          ((((bound_x _ _).pow 3).C_mul _).mono (by decide))⟩
      · unfold extra at he
        simp only [localCost,totalCost,extra,ho,he,liftY,ite_true,ite_false,south,subst_y]
        exact ⟨((bound_y _ _).mono (by decide)).sub
          ((((bound_x _ _).pow 3).C_mul _).mono (by decide)),(bound_y _ _).mono (by decide)⟩
    have hb : Bound (inward 19 6) (stem a b c d (liftY s.i d)) 0 := by
      intro m _
      rw [wt_inward]
      omega
    simp only [part,ho,ite_true,map_mul,stem]
    exact ⟨(hh.1.mul ht.left).mono (by omega),(hb.mul ht.right).mono (by omega),
      (hh.2.mul ht.high).mono (by omega)⟩
  · simp only [part,localCost,totalCost,ho,Bool.false_eq_true,ite_false]
    exact ⟨ht.left.mono (by omega),ht.right.mono (by omega),ht.high.mono (by omega)⟩

def term (V : Plane K) (d : K) (s : Cell) (z : K) := x K^s.i*(C z*part V d s)

theorem band_term (hv : Band V 1 d a b c) (he : e = 6 ∨ e = 7) {s : Cell}
    (hs : s ∈ cells e) (z : K) : Band (term V d s z) e d a b c := by
  obtain ⟨h₁,h₂,h₃⟩ := costs he hs
  obtain ⟨hl,hr,hh⟩ := costs_part hv s
  unfold term
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [south,map_mul,map_pow,subst_x,subst_C]
    exact (((bound_x K (inward 19 5)).pow s.i).mul (hl.C_mul z)).mono (by simp;omega)
  · simp only [stem,bend,center,map_mul,map_pow,subst_x,subst_C]
    exact (((bound_x K (inward 19 6)).pow s.i).mul (hr.C_mul z)).mono (by simp;omega)
  · exact (((bound_x K (dir 1 2)).pow s.i).mul (hh.C_mul z)).mono (by simp [dir];omega)


end J2.Sixfold392

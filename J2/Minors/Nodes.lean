module

public import J2.Minors.Moving
public import J2.Poles.Nodes
public import J2.Residue.TwoCenters

/-! # A moving polynomial basis for simple and double evaluations -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {s t : Finset K} {z : K}

def lines (α : K → K) (s : Finset K) : Plane K :=
  ∏ i ∈ s, Cubic.line i (α i)

theorem lines_split (α : K → K) (hz : z ∈ s) :
    lines α s = Cubic.line z (α z)*lines α (s.erase z) :=
  (Finset.mul_prod_erase s (fun i => Cubic.line i (α i)) hz).symm

theorem lines_border (α : K → K) (s : Finset K) : border (lines α s) = nodes s := by
  simp [lines,Cubic.line,map_prod,nodes]

theorem lines_bound (α : K → K) (s : Finset K) : Bound (axis 1) (lines α s) s.card := by
  induction s using Finset.induction_on with
  | empty => simpa [lines] using (bound_C (axis 1) (1:K))
  | @insert i s hi ih =>
    have hl : Bound (axis 1) (Cubic.line i (α i)) 1 :=
      ((bound_y _ _).sub ((bound_C _ _).mono (by decide))).sub (((bound_x _ _).C_mul _).mono
        (by decide))
    rw [lines,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_comm (s.card:ℤ)]
    exact hl.mul ih

/-- The first set supplies the values and the second set the first derivatives.
The latter is a subset of the former in applications. -/
abbrev Slot (s t : Finset K) := (↥s ⊕ ↥t)

def probes (α : K → K) (s t : Finset K) : Slot s t → Plane K :=
  Sum.elim (fun i => lines α (s.erase i.val))
    (fun i => lines α s * lines α (t.erase i.val))

theorem probes_low (α : K → K) (i : Slot s t) :
    Low (probes α s t i) (s.card+t.card) := by
  cases i with
  | inl i =>
    have := Finset.card_pos.mpr (show s.Nonempty from ⟨_,i.property⟩)
    apply (lines_bound α (s.erase i.val)).mono
    rw [Finset.card_erase_of_mem i.property]
    omega
  | inr i =>
    have := Finset.card_pos.mpr (show t.Nonempty from ⟨_,i.property⟩)
    apply ((lines_bound α s).mul (lines_bound α (t.erase i.val))).mono
    rw [Finset.card_erase_of_mem i.property]
    omega

theorem sum_values (s : Finset K) (v : ↥s → K) (i : ↥s) :
    (∑ j, C (v j)*nodes (s.erase j.val)).eval i.val =
      v i*(nodes (s.erase i.val)).eval i.val := by
  rw [eval_finsetSum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),eval_mul,eval_C]
  intro j _ h
  have hn : i.val ∈ s.erase j.val :=
    Finset.mem_erase.mpr ⟨(fun e => h (Subtype.ext e.symm)),i.property⟩
  rw [nodes_split hn]
  simp

theorem probes_free (α : K → K) (s t : Finset K) : FreeBorder (probes α s t) := by
  intro v hv
  let a (i : ↥s) := v (.inl i)
  let b (i : ↥t) := v (.inr i)
  have he : (∑ i : ↥s, C (a i)*nodes (s.erase i.val)) +
      nodes s*(∑ i : ↥t, C (b i)*nodes (t.erase i.val)) = 0 := by
    rw [Fintype.sum_sum_type] at hv
    simp only [probes,Sum.elim_inl,Sum.elim_inr,map_mul,lines_border] at hv
    rw [Finset.mul_sum]
    simpa only [a,b,mul_left_comm (nodes s) (C _)] using hv
  have ha (i : ↥s) : a i = 0 := by
    have hx := congrArg (eval i.val) he
    have hz : (nodes s).eval i.val = 0 := by rw [nodes_split i.property]; simp
    rw [eval_add,sum_values,eval_mul,hz,zero_mul,add_zero,eval_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_right (nodes_eval (by simp))
  simp only [ha,map_zero,zero_mul,Finset.sum_const_zero,zero_add] at he
  have h₁ := (mul_eq_zero.mp he).resolve_left (nodes_monic s).ne_zero
  rintro (i|i)
  · exact ha i
  have hx := congrArg (eval i.val) h₁
  rw [sum_values,eval_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_right (nodes_eval (by simp))

end J2.Minors

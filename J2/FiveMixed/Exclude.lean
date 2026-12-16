module

public import J2.FiveMixed.First
public import J2.FiveMixed.Balance

/-! # Eliminating the early reverse split on the mixed graph -/

@[expose] public section
noncomputable section
namespace J2.FiveMixed
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f L S T A B : K[X]} {J a b w v : K} {i j k m n : ℕ}

open scoped Classical
open Sixteen

omit [IsAlgClosed K] in
theorem mixed_sum {g : K → K} (h : Mother f L a b) (hp : positionForm a b = 0)
    (hw : Balance L g) (hb : g b = 0) : False := by
  have hs := hw.sum
  rw [h.roots,Finset.sum_pair h.sep,hb,add_zero] at hs
  have he := hw.simple a h.simple
  rw [hs,h.factor,derivative_mul,derivative_X_sub_C] at he
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,one_mul,
    add_zero,eval_pow,zero_sub] at he
  apply trace_ne h.bn hp
  apply mul_left_cancel₀ (pow_ne_zero 3 h.an)
  rw [mul_zero]
  linear_combination he

theorem mixed (h : Mother f L a b) (hf : Face 2 3 4 14 16 P Q f J)
    (hl : ∀ z, f.rootMultiplicity z ≤ 2) (hb : Bound (dir (-1) 6) P 192)
    (hd : (coeffX P 1).natDegree ≤ 28) (hz : Gap P)
    (hp : Cover.Character 4 5 3 P) (hq : Cover.Character 4 5 2 Q)
    (hh : AtIndex P Q 32 256 3 0) : False := by
  obtain ⟨g,hg,hg'⟩ := balance hf h.orbits hp hq hh
  obtain ⟨S,hc⟩ := hf.clock
  exact mixed_sum h (h.position hc) hg (hg' (h.first_zero hf hl hb hd hz) _ h.double)

end J2.FiveMixed

namespace J2.Sixteen
open Polynomial Residue Poles Cluster FiveMixed

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

theorem Fifth.early (h : Fifth P Q R H f L J b) (hr : Reverse P)
    (hz : entry R 21 39 = 0) :
    Opposite.masses L = [1,1,1] ∧
    (∃ S, Clock 14 4 (GD.unitLeading (col H)) S 1) ∧
    (∃ g, Balance L g) := by
  obtain ⟨α,β,J',ha,_,s⟩ := h.toColumn.child h.toOnSlope
  have hv := h.first_value
  rw [hz] at hv
  have ht := hv.next (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
    (j := 3) (M := 256) rfl (by decide)
  have hh := ht.scale_zero ha β
  have hp := (h.tie.first.focus_character_of_dvd (u := 4) (E := 3)
    (by decide) (by decide) (by decide)).scale α
  have hq := (h.tie.second.focus_character_of_dvd (u := 4) (E := 2)
    (by decide) (by decide) (by decide)).scale β
  rcases h.orders with hl|hl
  · obtain ⟨g,hg,_⟩ := balance s h.orbits hp hq hh
    exact ⟨hl,s.clock,g,hg⟩
  obtain ⟨a,b',hm⟩ := mother s.monic h.orbits hl
  have hu := Cluster.top h.tie.first h.tie.bp (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero))
  exact (FiveMixed.mixed hm s (bound_orders h.orbits h.orders) (hu.bound.C_mul α)
    (first_degree h.tie.first α) (h.child_gap hr α) hp hq hh).elim

end J2.Sixteen

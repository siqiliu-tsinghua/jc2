module

public import J2.TwoForty.Eleven.System
public import J2.Eleven.Angle

/-! # The three homogeneous solutions in each of the two reductions at 19 -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven

def det3 {R : Type*} [CommRing R] (a b c : R × R × R) :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1)+
  a.2.1*(b.2.2*c.1-b.1*c.2.2)+a.2.2*(b.1*c.2.1-b.2.1*c.1)

namespace Table

abbrev F₁₉ := ZMod 19

def bin (n : ℕ) : Seq F₁₉ := fun i => n.choose i

def base (e : Bool) : Params F₁₉ :=
  let l : List F₁₉ := if e then [18,1,18,1,18,1,18,1,18,1,18,1,18,1]
    else [9,15,17,9,2,7,2,9,17,15,9,6,16,1]
  ⟨fun i => l[i]?.getD 0,0,0,0⟩

def simple : Params F₁₉ := ⟨fun _ => 0,1,0,0⟩
def fixed : Params F₁₉ := ⟨fun i => if i = 0 then 3 else 0,0,6,1⟩

def above (f : Seq F₁₉) (p : Params F₁₉) : Bool :=
  decide ((∀ i : Fin 12, high f p (i.val+1) = 0) ∧
    rowTwo 3 f p 0 = 1920*p.s ∧ rowThree 3 f p 0 = 61440*p.s)

theorem valid {f : Seq F₁₉} {p : Params F₁₉} (h : above f p = true) :
    Conditions f p := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true h
  refine ⟨fun i hi hi' => ?_,hb,hc⟩
  simpa only [Nat.sub_add_cancel hi] using ha ⟨i-1,by omega⟩

def test (e : Bool) (n m d : ℕ) : Bool :=
  let f := bin n
  let a := read f (bin m)
  above f (base e) && above f simple && above f fixed &&
    decide (det3 (a (base e)) (a simple) (a fixed) = d ∧ (d:F₁₉) ≠ 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first : test false 2 9 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem second : test true 7 3 2 = true := by decide +kernel

end Table

end J2.TwoForty.AtEleven

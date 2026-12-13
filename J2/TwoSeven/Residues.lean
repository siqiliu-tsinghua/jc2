module

public import J2.TwoSeven.Specialize
public import J2.Check.Reduction

/-! # All nineteen coefficients of the reduced leading pair -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Good IsLocalRing Check OneSixtyEight.Seven

def asValues (n : ℕ) (l : List ℕ) : Values :=
  (List.range l.length).map fun i => (label (n+i),l[i]?.getD 0)

def headP : List ℕ := [1,300,299,254,623,233,948,40]
def headQ : List ℕ := [1,450,397,610,701,457,242,290,897,8,141]

def quotients : Values :=
  [(239,150),(241,503),(251,352),(257,609),(263,609),(269,949),(271,897)]

def inputValues := quotients ++ quotients ++ quotients

theorem checkHeads :
    ((asValues 0 headP) ++ (asValues 16 headQ)).all
      (fun t => fits 1009 inputValues facts t.1 t.2) = true := by
  decide +kernel

variable {K : Type*} [Field K] {A : ValuationSubring K} {σ : ℕ → K}
  {P Q : Plane K} {J h : K} {l : List ℕ} {n : ℕ}

theorem asValues_read (g : Known A σ (asValues n l)) {i : ℕ} (hi : i < l.length) :
    Red A (value σ (label (n+i))) (l[i]?.getD 0) :=
  g _ _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

theorem CornerValues.known (g : CornerValues A σ) : Known A σ inputValues := by
  have h : Known A σ quotients := by
    intro x y he
    simp only [quotients,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g.one
    · exact g.two
    · exact g.three
    · exact g.four
    · exact g.five
    · exact g.six
    · exact g.seven
  exact (h.append h).append h

def ReadEdge (A : ValuationSubring K) (e : ℕ) (P : Plane K) (s : K) (l : List ℕ) :=
  ∀ i < l.length, Red A (s^i*edge e P i) (l[i]?.getD 0)

theorem Joint.residues [CharZero K] (g : Joint P Q h J) :
    ∃ (A : ValuationSubring K) (s : K), CharP (ResidueField A) 1009 ∧ s ≠ 0 ∧
      ReadEdge A 2 P s headP ∧ ReadEdge A 3 Q s headQ := by
  obtain ⟨s,σ,hs,hf,he,hp,hq⟩ := g.normalize
  obtain ⟨A,hA,hc⟩ := corner_values hf he
  have hw := hc.known.read_all hf.rows (p := 1009) checkHeads
  have hl : Known A σ (asValues 0 headP) := fun _ _ hy => hw _ _ (List.mem_append_left _ hy)
  have hr : Known A σ (asValues 16 headQ) := fun _ _ hy => hw _ _ (List.mem_append_right _ hy)
  refine ⟨A,s,hA,hs,?_,?_⟩
  · intro i hi
    have hi' : i ≤ 7 := Nat.le_of_lt_succ hi
    simpa only [Nat.zero_add,hp i hi'] using asValues_read hl hi
  · intro i hi
    have hi' : i ≤ 10 := Nat.le_of_lt_succ hi
    simpa only [hq i hi'] using asValues_read hr hi

end J2.TwoSeven

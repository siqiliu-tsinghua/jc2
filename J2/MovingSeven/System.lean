module

public import J2.MovingSeven.Series
public import J2.Check.Target
public import J2.Check.PackedTree

/-! # Reduction of the moving-center obstruction to a homogeneous system of degree six -/

@[expose] public section
noncomputable section
namespace J2.MovingSeven
open Polynomial TwoTwentyEight TwoTwentyEight.Candidate Check

open Check.Packed

def seventhKey := label 47

def system (i j : Fin 5) : List Expr :=
  equation i j :: merge (gapL true i j) (gapR true i j) ::
    ((Check.residual movingQBook ++ [cubicRow]).map (specialize i j))

def check (i j : Fin 5) (l : Multipliers) := Terms.test 5189 (system i j) (seventhKey^6) l

variable {K : Type*} [Field K] [CharP K 5189] (c : Candidate K true)

attribute [local irreducible] Means

theorem system_ok : Relations c.assign angleKey (system c.i c.j) := by
  apply Relations.cons _ c.angle_ok
  have h := Means.merge c.left_ok c.right_ok
  have hh : c.L+c.R = 0 := c.data.cases.1
  rw [hh] at h
  apply Relations.cons _ h
  have ho := c.second_ok 1 7 4 (by simpa using c.data.cases.2.1)
  have hq := (ho.modBatch movingQ_cert).residual
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have he := c.specialize_ok s
  rcases List.mem_append.mp hs with hs|hs
  · rwa [hq s hs] at he
  obtain rfl := List.mem_singleton.mp hs
  rwa [cubicRow_ok c] at he

theorem seventh_zero (cert : ∀ i j, ∃ l, check i j l = true) : c.D.coeff 7 = 0 := by
  obtain ⟨l,hl⟩ := cert c.i c.j
  have h := Terms.force (p := 5189) (x := seventhKey^6) (l := l) (system_ok c) hl
  have hv : value c.assign seventhKey = c.D.coeff 7 := c.val (i := 47) (by decide)
  rw [value_pow,hv] at h
  exact eq_zero_of_pow_eq_zero h

end J2.MovingSeven

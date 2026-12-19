module

public import J2.ThreeEightyFour.AtlasInput
public import J2.Cluster.Tree
public import J2.CommonRow.Compatible

/-! # Eleven initial choices and the refinements at multiplicities twelve and four -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial GD Poles Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

set_option maxHeartbeats 3600000

def firstList : List Choice := [
  ⟨1,1,8,2,23,[1]⟩,
  ⟨1,1,8,2,1,[23]⟩,
  ⟨1,1,8,2,0,[23,1]⟩,
  ⟨1,2,40,5,0,[12]⟩,
  ⟨5,4,8,7,20,[1]⟩,
  ⟨5,4,8,7,0,[2,1,1,1,1]⟩,
  ⟨5,4,8,7,0,[2,2,1,1]⟩,
  ⟨5,4,8,7,0,[2,2,2]⟩,
  ⟨5,4,8,7,0,[4,2]⟩,
  ⟨9,7,8,12,17,[1]⟩,
  ⟨17,13,8,22,11,[1]⟩]

theorem first_list : live 2 3 32 3 32 0 1 24 = firstList := by decide +kernel

def dozenList : List Choice := [
  ⟨3,1,4,2,11,[1]⟩,
  ⟨3,1,4,2,1,[11]⟩,
  ⟨3,1,4,2,0,[11,1]⟩]

theorem dozen_list : live 2 3 40 5 12 0 1 12 = dozenList := by decide +kernel

def fourList : List Choice := [
  ⟨1,1,4,6,3,[1]⟩,
  ⟨1,1,4,6,1,[3]⟩,
  ⟨1,1,4,6,0,[3,1]⟩]

theorem four_list : live 2 3 8 7 2 0 1 4 = fourList := by decide +kernel

end J2.ThreeEightyFour.Atlas

module

public import J2.Sieve.CornerCheck

/-! # A short witness for the forty-twofold corner -/

@[expose] public section
namespace J2.Sieve.CornerOrder

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem fortyTwoGrid : gridTree 2 3 42 12 1 0 1 42 = true := by
  rw [gridTree,Bool.or_eq_true]
  right
  apply someUpTo_of (i := 6) (by decide)
  refine (Bool.and_eq_true _ _).mpr ⟨by decide,?_⟩
  apply someUpTo_of (i := 1) (by decide)
  refine (Bool.and_eq_true _ _).mpr ⟨by decide,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨18,by decide,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,List.any_eq_true.mpr ⟨1,by decide,by decide +kernel⟩⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,(Bool.or_eq_true _ _).mpr
    (.inr (List.any_eq_true.mpr ⟨1,by decide,by decide +kernel⟩))⟩
  refine (Bool.and_eq_true _ _).mpr ⟨by decide,(Bool.or_eq_true _ _).mpr (.inr ?_)⟩
  change gridTree 2 3 41 30 5 1 6 18 = true
  decide +kernel

private theorem fortyTwoTree : survives 2 3 42 12 1 42 = true := by
  rw [survives,Bool.or_eq_true]
  right
  apply someUpTo_of (i := 6) (by decide)
  refine (Bool.and_eq_true _ _).mpr ⟨by decide,?_⟩
  apply someUpTo_of (i := 1) (by decide)
  refine (Bool.and_eq_true _ _).mpr ⟨by decide,?_⟩
  exact List.any_eq_true.mpr ⟨18,by decide,by decide +kernel⟩

open Cluster

private theorem tripleEight : tree 2 3 41 30 5 3 1 6 24 = true := by
  have u : ChildStep 2 3 30 5 24 1 1 6 4 8 := by
    constructor
    · constructor <;> decide
    all_goals decide
  rw [tree,Bool.or_eq_true]
  refine .inr (List.any_eq_true.mpr ⟨⟨1,1,6,4,0,[8,8,8]⟩,?_,?_⟩)
  · exact mem_choices u (by decide) (by decide) (by decide) (by decide)
      (by simp) (by decide) (by decide)
  decide +kernel

private theorem cluster42 : tree 2 3 42 12 1 6 0 1 42 = true := by
  rw [tree,Bool.or_eq_true]
  refine .inr (List.any_eq_true.mpr ⟨⟨1,6,30,5,24,[3]⟩,by decide +kernel,?_⟩)
  simp only [Choice.proceed,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨⟨by decide,.inr tripleEight⟩,by decide +kernel⟩

private def e42 : Edge := ⟨84,48,2,1,12,1,42⟩
private def c42 : Candidate := ⟨132,⟨2,3,e42⟩⟩


private theorem hg : c42.grid = true := fortyTwoGrid

private theorem ha : e42.admits 2 3 [42] 42 = true := by
  refine (Bool.or_eq_true _ _).mpr (.inr ((Bool.and_eq_true _ _).mpr ⟨by decide,
    (Bool.or_eq_true _ _).mpr (.inr ((Bool.and_eq_true _ _).mpr ⟨by decide,fortyTwoGrid⟩))⟩))

private theorem ht : e42.cornerTest 2 3 (0,[42]) = true := by
  simp only [Edge.cornerTest,Cluster.good,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨by decide +kernel,.inr cluster42⟩

private theorem hc : (!(corners e42 2 3).isEmpty) = true := by
  rw [corners,show e42.allocations = [(0,[42])] by decide +kernel]
  simp [ht,ha]

private theorem hs : screen e42 2 3 c42 = true := by
  rw [screen,ite_eq_left (by decide),hc,hg]
  decide +kernel

/-- Keep the last filter opaque while enumerating the possible degree ratios. -/
private def select (lo hi : ℕ) (w : Edge) (test : ℕ → ℕ → Candidate → Bool) : List Candidate :=
  over (hi/(w.M+w.B)) fun s =>
    let g := hi/s
    if lo ≤ s*g ∧ w.M+w.B ≤ g then
      (List.range s).flatMap fun r =>
        if 1 < r ∧ Nat.Coprime r s ∧ (w.D ∣ w.c*g ∨ s ≤ hi-lo) ∧ w.rigidTest r s then
          (intervalAssign lo hi ⟨r,s,w⟩).filter (test r s)
        else []
    else []

private theorem select42 (test : ℕ → ℕ → Candidate → Bool) :
    select 396 398 e42 test = [c42].filter (test 2 3) := by
  have hi : intervalAssign 396 398 ⟨2,3,e42⟩ = [c42] := by decide +kernel
  rw [select,over,show List.range (398/(e42.M+e42.B)+1) = [0,1,2,3] by decide]
  simp only [List.flatMap_cons,List.flatMap_nil]
  rw [ite_eq_right (by decide),ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_left (by decide),
    show List.range 1 = [0] by decide,show List.range 2 = [0,1] by decide,
    show List.range 3 = [0,1,2] by decide]
  simp only [List.flatMap_cons,List.flatMap_nil]
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),
    ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left (by decide),hi]
  simp only [List.nil_append,List.append_nil]

private theorem corner42 : checkEdge 396 398 e42 = [c42] := by
  refine (select42 (fun r s q => survives r s e42.k e42.D e42.c e42.k && screen e42 r s q)).trans ?_
  have ht' : survives 2 3 e42.k e42.D e42.c e42.k = true := fortyTwoTree
  simp only [List.filter_cons,ht',hs,Bool.true_and,ite_true,List.filter_nil]

private def lower : List Candidate :=
  ((List.range 48).flatMap fun B =>
    if 3 ≤ B then over (84/2) fun u =>
      if u*B/84 < u then withSlope 84 B u (u*B/84) else []
    else []).flatMap (checkEdge 396 398)

private def lastRow (start len : ℕ) : List Edge :=
  (List.range' start len).map fun k => ⟨84,48,2,1,12,1,k⟩

private theorem split84 : checkBlock 396 398 84 1 = lower ++
    (lastRow 13 9).flatMap (checkEdge 396 398) ++
    (lastRow 22 6).flatMap (checkEdge 396 398) ++
    (lastRow 28 5).flatMap (checkEdge 396 398) ++
    (lastRow 33 4).flatMap (checkEdge 396 398) ++
    (lastRow 37 5).flatMap (checkEdge 396 398) ++ checkEdge 396 398 e42 := by
  have hw : (over (84/2) fun u =>
      if u*48/84 < u then withSlope 84 48 u (u*48/84) else []) =
      lastRow 13 9 ++ lastRow 22 6 ++ lastRow 28 5 ++ lastRow 33 4 ++ lastRow 37 5 ++ [e42] :=
    by decide +kernel
  dsimp only [checkBlock]
  rw [show List.range' 84 1 = [84] by decide,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  conv_lhs =>
    arg 2
    rw [over,show List.range (min (84-1) (398/3-84)+1) = List.range 48 ++ [48] by decide,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      ite_eq_left (by decide),hw]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc,lower]

theorem at84 : checkBlock 396 398 84 1 = [
    ⟨132,⟨2,3,⟨84,24,4,1,12,3,9⟩⟩⟩,
    ⟨132,⟨2,3,⟨84,24,4,1,12,3,12⟩⟩⟩,
    ⟨132,⟨2,3,⟨84,30,3,1,6,2,17⟩⟩⟩,
    ⟨132,⟨2,3,⟨84,30,3,1,6,2,24⟩⟩⟩,
    ⟨132,⟨2,3,⟨84,30,3,1,6,2,26⟩⟩⟩,
    ⟨132,⟨2,3,⟨84,48,2,1,12,1,33⟩⟩⟩,
    ⟨132,⟨2,3,⟨84,48,2,1,12,1,42⟩⟩⟩] := by
  have ha : lower = [
    ⟨132,⟨2,3,⟨84,24,4,1,12,3,9⟩⟩⟩,
    ⟨132,⟨2,3,⟨84,24,4,1,12,3,12⟩⟩⟩,
    ⟨132,⟨2,3,⟨84,30,3,1,6,2,17⟩⟩⟩,
    ⟨132,⟨2,3,⟨84,30,3,1,6,2,24⟩⟩⟩,
    ⟨132,⟨2,3,⟨84,30,3,1,6,2,26⟩⟩⟩] := by decide +kernel
  have hb : (lastRow 13 9).flatMap (checkEdge 396 398) = [] := by decide +kernel
  have hc : (lastRow 22 6).flatMap (checkEdge 396 398) = [] := by decide +kernel
  have hd : (lastRow 28 5).flatMap (checkEdge 396 398) = [] := by decide +kernel
  have he : (lastRow 33 4).flatMap (checkEdge 396 398) =
      [⟨132,⟨2,3,⟨84,48,2,1,12,1,33⟩⟩⟩] := by decide +kernel
  have hf : (lastRow 37 5).flatMap (checkEdge 396 398) = [] := by decide +kernel
  rw [split84,corner42,ha,hb,hc,hd,he,hf]
  rfl

end J2.Sieve.CornerOrder

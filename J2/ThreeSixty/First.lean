module

public import J2.ThreeSixty.Table
public import J2.Path.Apply
public import J2.ThreeSixty.Eleven
public import J2.ThreeSixty.Horizontal
public import J2.ThreeSixty.SmallSeven
public import J2.ThreeSixty.Quintic
public import J2.ThreeSixty.Four
public import J2.ThreeSixty.Thirteen
public import J2.Triple710.End
public import J2.Triple38.End
public import J2.Five360.End
public import J2.TwentyOne360.End
public import J2.TwentyThree.End
public import J2.ThreeSixty.Seventeen
public import J2.Seventeen360.End
public import J2.ThreeFortyFour.TwentyFour
public import J2.ThreeSixty.Sides
public import J2.ThreeSixty.TwentySix
public import J2.ThreeSixty.Nine
public import J2.Eight360.End
public import J2.ThreeSixty.Fourteen
public import J2.Fourteen360.End
public import J2.High360.End
public import J2.ThreeSixty.SideTen
public import J2.ThreeSixty.HighTen
public import J2.ThreeSixty.HighFourteen
public import J2.ThreeSixty.Six
public import J2.ThreeSixty.DoubleEleven
public import J2.ThreeSixty.SideTriple
public import J2.ThreeSixty.SixPair
public import J2.ThreeSixty.TenPair
public import J2.ThreeSixty.Twenty

/-! # Removing 70 verified cases from the list at degree 360 -/

@[expose] public section
namespace J2.ThreeSixty
open Sieve

variable {K : Type*} [Field K]

def Reduces (K : Type*) [Field K] (xs ys : List Track) : Prop :=
  ∀ t ∈ xs, ¬ t.excluded K → t ∈ ys

theorem remove {t : Track} {xs ys : List Track}
    (e : t.excluded K) (h : Reduces K xs ys) : Reduces K (t::xs) ys := by
  intro u hu hn
  rcases List.mem_cons.mp hu with rfl|hm
  · exact (hn e).elim
  exact h _ hm hn

theorem keep {t : Track} {xs ys : List Track} (h : Reduces K xs ys) :
    Reduces K (t::xs) (t::ys) := by
  intro u hu hn
  rcases List.mem_cons.mp hu with rfl|hm
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (h _ hm hn)

def afterFirst : List Track := [
    track 2 3 105 15 20 5 5 1 5 4 2 ⟨105,15,[(⟨105,15,17,2,15⟩,[5])]⟩ [105],
    track 2 3 100 20 20 5 5 1 5 4 2 ⟨100,20,[(⟨100,20,16,3,20⟩,[5])]⟩ [100],
    track 2 3 105 15 20 5 5 1 5 4 3 ⟨105,15,[(⟨105,15,17,2,15⟩,[5])]⟩ [105],
    track 2 3 100 20 20 5 5 1 5 4 3 ⟨100,20,[(⟨100,20,16,3,20⟩,[5])]⟩ [100],
    track 2 3 112 8 28 8 4 1 4 3 7 ⟨28,4,[]⟩ [28, 28, 28, 28],
    track 3 5 60 12 30 12 3 1 6 2 10 ⟨30,3,[]⟩ [30, 30],
    track 3 5 54 18 33 12 3 1 3 2 7 ⟨54,18,[(⟨54,18,7,2,18⟩,[3])]⟩ [54],
    track 3 4 75 15 35 15 5 2 5 3 7 ⟨35,5,[]⟩ [35, 35, 5],
    track 5 8 36 9 36 9 9 2 9 7 2 ⟨36,9,[]⟩ [36],
    track 2 3 105 15 40 10 5 1 10 4 6 ⟨105,15,[(⟨105,15,13,1,15⟩,[5])]⟩ [105],
    track 2 3 100 20 40 10 5 1 10 4 6 ⟨100,20,[(⟨100,20,6,1,20⟩,[10])]⟩ [100],
    track 3 5 54 18 42 15 3 1 3 2 7 ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩ [54],
    track 4 5 54 18 42 15 3 1 3 2 14 ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩ [54],
    track 4 5 60 12 44 12 4 1 4 3 5 ⟨44,4,[]⟩ [44, 4, 4, 4, 4],
    track 2 3 96 24 44 12 4 1 4 3 7 ⟨96,12,[(⟨96,24,13,3,12⟩,[4])]⟩ [96],
    track 3 5 60 12 44 12 4 1 4 3 11 ⟨44,4,[]⟩ [44, 4, 4, 4, 4],
    track 2 3 100 20 45 10 5 1 5 4 2 ⟨100,20,[(⟨100,20,11,2,20⟩,[5])]⟩ [100],
    track 2 3 100 20 45 10 5 1 5 4 3 ⟨100,20,[(⟨100,20,11,2,20⟩,[5])]⟩ [100],
    track 3 4 75 15 45 10 5 1 5 4 9 ⟨75,15,[(⟨75,15,6,1,15⟩,[5])]⟩ [75],
    track 3 5 54 18 51 18 3 1 3 2 7 ⟨51,3,[]⟩ [51, 3],
    track 4 5 56 16 56 16 4 1 8 3 12 ⟨56,8,[]⟩ [56],
    track 2 3 90 30 57 21 3 1 6 2 17 ⟨90,15,[(⟨90,30,11,3,15⟩,[3])]⟩ [90],
    track 2 5 60 12 60 12 6 1 12 5 4 ⟨60,12,[]⟩ [60],
    track 3 5 60 12 60 12 6 1 12 5 5 ⟨60,12,[]⟩ [60],
    track 3 5 60 12 60 12 6 1 12 5 6 ⟨60,12,[]⟩ [60],
    track 4 5 60 12 60 12 6 1 12 5 6 ⟨60,12,[]⟩ [60],
    track 2 3 90 30 66 24 3 1 6 2 17 ⟨90,30,[(⟨90,30,4,1,30⟩,[6])]⟩ [90],
    track 3 4 72 18 72 18 9 2 18 7 4 ⟨72,18,[]⟩ [72],
    track 3 4 72 18 72 18 9 2 18 7 6 ⟨72,18,[]⟩ [72],
    track 3 4 72 18 72 18 9 2 18 7 8 ⟨72,18,[]⟩ [72],
    track 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩ [76, 8, 8, 4, 4],
    track 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩ [76, 8, 8, 8],
    track 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩ [76, 12, 4, 4, 4],
    track 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩ [76, 12, 8, 4],
    track 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩ [76, 12, 12],
    track 2 3 96 24 76 20 4 1 4 3 7 ⟨96,12,[(⟨96,24,5,1,12⟩,[4])]⟩ [96],
    track 2 3 100 20 80 20 5 1 20 4 10 ⟨80,5,[]⟩ [80, 5, 5, 5, 5],
    track 2 3 100 20 80 20 5 1 20 4 12 ⟨80,5,[]⟩ [80, 5, 5, 5, 5],
    track 2 3 100 20 80 20 5 1 20 4 13 ⟨80,5,[]⟩ [80, 5, 5, 5, 5],
    track 2 3 100 20 80 20 5 1 20 4 14 ⟨80,5,[]⟩ [80, 5, 5, 5, 5],
    track 2 3 100 20 80 20 5 1 20 4 16 ⟨80,5,[]⟩ [80, 5, 5, 5, 5],
    track 2 3 85 35 85 35 5 2 5 3 9 ⟨85,5,[]⟩ [85],
    track 2 3 100 20 90 20 5 1 10 4 6 ⟨90,5,[]⟩ [90, 5, 5],
    track 2 3 100 20 90 20 5 1 10 4 14 ⟨90,5,[]⟩ [90, 5, 5],
    track 2 3 90 30 90 30 10 3 30 7 6 ⟨90,30,[]⟩ [90],
    track 2 3 90 30 90 30 10 3 30 7 8 ⟨90,30,[]⟩ [90],
    track 2 3 96 24 92 24 4 1 4 3 7 ⟨92,4,[]⟩ [92, 4],
    track 2 3 100 20 95 20 5 1 5 4 2 ⟨95,5,[]⟩ [95, 5],
    track 2 3 100 20 95 20 5 1 5 4 3 ⟨95,5,[]⟩ [95, 5],
    track 2 3 100 20 100 20 7 1 40 6 10 ⟨100,20,[]⟩ [100]]

set_option Elab.async false in
theorem reduceFirst [CharZero K] [IsAlgClosed K] :
    Reduces K (afterNine 360 360) afterFirst := by
  rw [to360]
  unfold afterFirst
  apply keep
  apply keep
  apply keep
  apply keep
  refine remove (fun g => sevenSmall g) ?_
  refine remove (fun g => Eight360.track6 g) ?_
  refine remove (fun g => Triple710.exclude g.toBranch) ?_
  apply keep
  apply keep
  refine remove (fun g => sideTen g) ?_
  apply keep
  refine remove (fun g => Eight360.track12 g) ?_
  refine remove (fun g => Eight360.track13 g) ?_
  refine remove (fun g => elevenDouble g) ?_
  refine remove (fun g => six g) ?_
  apply keep
  apply keep
  refine remove (fun g => Triple38.exclude g.toBranch) ?_
  refine remove (fun g => mixedNine g) ?_
  refine remove (fun g => sideNine g) ?_
  apply keep
  apply keep
  refine remove (fun g => sideTriple g) ?_
  apply keep
  refine remove (fun g => Eight360.track25 g) ?_
  refine remove (fun g => Eight360.track25 g) ?_
  refine remove (fun g => Eight360.track25 g) ?_
  refine remove (fun g => Eight360.track25 g) ?_
  refine remove (fun g => Eight360.track25 g) ?_
  refine remove (fun g => Eight360.track25 g) ?_
  refine remove (fun g => Eight360.track31 g) ?_
  refine remove (fun g => Eight360.track32 g) ?_
  refine remove (fun g => elevenDirect g) ?_
  refine remove (fun g => elevenSide g) ?_
  apply keep
  apply keep
  refine remove (fun g => mixedSeven g) ?_
  refine remove (fun g => mixedSeven g) ?_
  refine remove (fun g => sideSeven g) ?_
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  refine remove (fun g => twoElevens g) ?_
  refine remove (fun g => highTen g) ?_
  refine remove (fun g => highTen g) ?_
  refine remove (fun g => highFourteen g) ?_
  refine remove (fun g => highFourteen g) ?_
  apply keep
  refine remove (fun g => Eight360.track51 g) ?_
  refine remove (fun g => fourteen g) ?_
  refine remove (fun g => thirteen g) ?_
  refine remove (fun g => nextEleven g) ?_
  apply keep
  refine remove (fun g => Fourteen360.two g) ?_
  refine remove (fun g => Fourteen360.three g) ?_
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  refine remove (fun g => Eight360.track63 g) ?_
  refine remove (fun g => twenty g) ?_
  refine remove (fun g => four g) ?_
  refine remove (fun g => Five360.exclude g.toBranch) ?_
  refine remove (fun g => TwentyOne360.exclude g.toBranch) ?_
  refine remove (fun g => shortSeventeen g) ?_
  refine remove (fun g => shortSeventeen g) ?_
  refine remove (fun g => twinSeventeen g) ?_
  apply keep
  refine remove (fun g => Eight360.track72 g) ?_
  refine remove (fun g => Eight360.track72 g) ?_
  refine remove (fun g => Eight360.track72 g) ?_
  refine remove (fun g => Eight360.track75 g) ?_
  refine remove (fun g => nine g) ?_
  refine remove (fun g => sixPair g) ?_
  refine remove (fun g => tenPair g) ?_
  apply keep
  refine remove (fun g => quintic g) ?_
  apply keep
  apply keep
  refine remove (fun g => High360.track83 g) ?_
  refine remove (fun g => tallSeventeen g) ?_
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  refine remove (fun g => Eight360.track91 g) ?_
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  refine remove (fun g => High360.track97 g) ?_
  refine remove (fun g => High360.track97 g) ?_
  refine remove (fun g => High360.track99 g) ?_
  refine remove (fun g => High360.track99 g) ?_
  refine remove (fun g => Seventeen360.exclude g) ?_
  refine remove (fun g => Seventeen360.exclude g) ?_
  refine remove (fun g => ThreeFortyFour.twentyFourBranch g.toBranch) ?_
  refine remove (fun g => ThreeFortyFour.twentyFourBranch g.toBranch) ?_
  refine remove (fun g => twentySix g) ?_
  refine remove (fun g => twentySix g) ?_
  apply keep
  refine remove (fun g => Eight360.track108 g) ?_
  refine remove (fun g => pair_eight g) ?_
  refine remove (fun g => High360.track110 g) ?_
  refine remove (fun g => High360.track111 g) ?_
  refine remove (fun g => TwentyThree.at360 g.toBranch) ?_
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  exact fun _ h => (List.not_mem_nil h).elim

end J2.ThreeSixty

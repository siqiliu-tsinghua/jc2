module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 345 through 349 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem at0 : block 345 349 0 20 = [] := by
  decide +kernel

private theorem at20 : block 345 349 20 6 = [
    ⟨115,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨115,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨69,⟨3,5,⟨24,9,3,1,3,2,7⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 345 349 26 4 = [
    ⟨116,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at30 : block 345 349 30 3 = [
    ⟨69,⟨3,5,⟨30,12,3,1,6,2,10⟩⟩⟩] := by
  decide +kernel

private theorem at33 : block 345 349 33 3 = [
    ⟨69,⟨3,5,⟨33,12,3,1,3,2,7⟩⟩⟩,
    ⟨87,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 345 349 36 3 = [
    ⟨116,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩] := by
  decide +kernel

private theorem at39 : block 345 349 39 3 = [
    ⟨115,⟨2,3,⟨40,10,5,1,10,4,6⟩⟩⟩] := by
  decide +kernel

private theorem at42 : block 345 349 42 2 = [
    ⟨69,⟨3,5,⟨42,15,3,1,3,2,7⟩⟩⟩,
    ⟨87,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩,
    ⟨69,⟨4,5,⟨42,15,3,1,3,2,14⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 345 349 44 2 = [
    ⟨116,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩,
    ⟨115,⟨2,3,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨115,⟨2,3,⟨45,10,5,1,5,4,3⟩⟩⟩,
    ⟨115,⟨2,3,⟨45,15,4,1,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 345 349 46 3 = [] := by
  decide +kernel

private theorem at49 : block 345 349 49 3 = [
    ⟨69,⟨3,5,⟨51,18,3,1,3,2,7⟩⟩⟩,
    ⟨87,⟨3,4,⟨51,18,3,1,3,2,11⟩⟩⟩,
    ⟨69,⟨4,5,⟨51,18,3,1,3,2,14⟩⟩⟩] := by
  decide +kernel

private theorem at52 : block 345 349 52 2 = [] := by
  decide +kernel

private theorem at54 : block 345 349 54 2 = [
    ⟨115,⟨2,3,⟨55,25,5,2,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at56 : block 345 349 56 2 = [] := by
  decide +kernel

private theorem at58 : block 345 349 58 2 = [] := by
  decide +kernel

private theorem at60 : block 345 349 60 1 = [
    ⟨116,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩,
    ⟨115,⟨2,3,⟨60,25,5,2,5,3,9⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 345 349 61 2 = [] := by
  decide +kernel

private theorem at63 : block 345 349 63 2 = [] := by
  decide +kernel

private theorem at65 : block 345 349 65 2 = [
    ⟨115,⟨2,3,⟨65,20,4,1,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at67 : block 345 349 67 2 = [] := by
  decide +kernel

private theorem at69 : block 345 349 69 2 = [
    ⟨115,⟨2,3,⟨70,15,5,1,5,4,2⟩⟩⟩,
    ⟨115,⟨2,3,⟨70,15,5,1,5,4,3⟩⟩⟩] := by
  decide +kernel

private theorem at71 : block 345 349 71 2 = [] := by
  decide +kernel

private theorem at73 : block 345 349 73 2 = [] := by
  decide +kernel

private theorem at75 : block 345 349 75 3 = [
    ⟨116,⟨2,3,⟨76,20,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at78 : block 345 349 78 3 = [
    ⟨115,⟨2,3,⟨80,35,5,2,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at81 : block 345 349 81 3 = [] := by
  decide +kernel

private theorem at84 : block 345 349 84 3 = [] := by
  decide +kernel

private theorem at87 : block 345 349 87 3 = [] := by
  decide +kernel

private theorem at90 : block 345 349 90 4 = [
    ⟨115,⟨2,3,⟨92,23,5,1,23,4,15⟩⟩⟩,
    ⟨116,⟨2,3,⟨92,24,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at94 : block 345 349 94 4 = [
    ⟨115,⟨2,3,⟨95,20,5,1,5,4,2⟩⟩⟩,
    ⟨115,⟨2,3,⟨95,20,5,1,5,4,3⟩⟩⟩] := by
  decide +kernel

private theorem at98 : block 345 349 98 5 = [] := by
  decide +kernel

private theorem at103 : block 345 349 103 6 = [] := by
  decide +kernel

private theorem at109 : block 345 349 109 5 = [] := by
  decide +kernel

theorem corners349 : cornerCases 345 349 = [
    ⟨115,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨115,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨69,⟨3,5,⟨24,9,3,1,3,2,7⟩⟩⟩,
    ⟨116,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨69,⟨3,5,⟨30,12,3,1,6,2,10⟩⟩⟩,
    ⟨69,⟨3,5,⟨33,12,3,1,3,2,7⟩⟩⟩,
    ⟨87,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩,
    ⟨116,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨115,⟨2,3,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨69,⟨3,5,⟨42,15,3,1,3,2,7⟩⟩⟩,
    ⟨87,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩,
    ⟨69,⟨4,5,⟨42,15,3,1,3,2,14⟩⟩⟩,
    ⟨116,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩,
    ⟨115,⟨2,3,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨115,⟨2,3,⟨45,10,5,1,5,4,3⟩⟩⟩,
    ⟨115,⟨2,3,⟨45,15,4,1,15,3,11⟩⟩⟩,
    ⟨69,⟨3,5,⟨51,18,3,1,3,2,7⟩⟩⟩,
    ⟨87,⟨3,4,⟨51,18,3,1,3,2,11⟩⟩⟩,
    ⟨69,⟨4,5,⟨51,18,3,1,3,2,14⟩⟩⟩,
    ⟨115,⟨2,3,⟨55,25,5,2,15,3,11⟩⟩⟩,
    ⟨116,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩,
    ⟨115,⟨2,3,⟨60,25,5,2,5,3,9⟩⟩⟩,
    ⟨115,⟨2,3,⟨65,20,4,1,15,3,11⟩⟩⟩,
    ⟨115,⟨2,3,⟨70,15,5,1,5,4,2⟩⟩⟩,
    ⟨115,⟨2,3,⟨70,15,5,1,5,4,3⟩⟩⟩,
    ⟨116,⟨2,3,⟨76,20,4,1,4,3,7⟩⟩⟩,
    ⟨115,⟨2,3,⟨80,35,5,2,15,3,11⟩⟩⟩,
    ⟨115,⟨2,3,⟨92,23,5,1,23,4,15⟩⟩⟩,
    ⟨116,⟨2,3,⟨92,24,4,1,4,3,7⟩⟩⟩,
    ⟨115,⟨2,3,⟨95,20,5,1,5,4,2⟩⟩⟩,
    ⟨115,⟨2,3,⟨95,20,5,1,5,4,3⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 345 349 0 20 94,
    at0,
    block_add 345 349 20 6 88,
    at20,
    block_add 345 349 26 4 84,
    at26,
    block_add 345 349 30 3 81,
    at30,
    block_add 345 349 33 3 78,
    at33,
    block_add 345 349 36 3 75,
    at36,
    block_add 345 349 39 3 72,
    at39,
    block_add 345 349 42 2 70,
    at42,
    block_add 345 349 44 2 68,
    at44,
    block_add 345 349 46 3 65,
    at46,
    block_add 345 349 49 3 62,
    at49,
    block_add 345 349 52 2 60,
    at52,
    block_add 345 349 54 2 58,
    at54,
    block_add 345 349 56 2 56,
    at56,
    block_add 345 349 58 2 54,
    at58,
    block_add 345 349 60 1 53,
    at60,
    block_add 345 349 61 2 51,
    at61,
    block_add 345 349 63 2 49,
    at63,
    block_add 345 349 65 2 47,
    at65,
    block_add 345 349 67 2 45,
    at67,
    block_add 345 349 69 2 43,
    at69,
    block_add 345 349 71 2 41,
    at71,
    block_add 345 349 73 2 39,
    at73,
    block_add 345 349 75 3 36,
    at75,
    block_add 345 349 78 3 33,
    at78,
    block_add 345 349 81 3 30,
    at81,
    block_add 345 349 84 3 27,
    at84,
    block_add 345 349 87 3 24,
    at87,
    block_add 345 349 90 4 20,
    at90,
    block_add 345 349 94 4 16,
    at94,
    block_add 345 349 98 5 11,
    at98,
    block_add 345 349 103 6 5,
    at103,
    at109]
  rfl

end J2.Sieve

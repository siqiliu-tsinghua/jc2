module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 370 through 374 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem at0 : block 370 374 0 20 = [] := by
  decide +kernel

private theorem at20 : block 370 374 20 6 = [] := by
  decide +kernel

private theorem at26 : block 370 374 26 4 = [
    ⟨124,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at30 : block 370 374 30 3 = [] := by
  decide +kernel

private theorem at33 : block 370 374 33 3 = [
    ⟨93,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 370 374 36 3 = [
    ⟨124,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩] := by
  decide +kernel

private theorem at39 : block 370 374 39 3 = [] := by
  decide +kernel

private theorem at42 : block 370 374 42 2 = [
    ⟨93,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 370 374 44 2 = [
    ⟨124,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 370 374 46 3 = [] := by
  decide +kernel

private theorem at49 : block 370 374 49 3 = [
    ⟨93,⟨3,4,⟨51,18,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at52 : block 370 374 52 2 = [] := by
  decide +kernel

private theorem at54 : block 370 374 54 2 = [] := by
  decide +kernel

private theorem at56 : block 370 374 56 2 = [] := by
  decide +kernel

private theorem at58 : block 370 374 58 2 = [] := by
  decide +kernel

private theorem at60 : block 370 374 60 1 = [
    ⟨124,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩,
    ⟨93,⟨3,4,⟨60,21,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 370 374 61 2 = [] := by
  decide +kernel

private theorem at63 : block 370 374 63 2 = [] := by
  decide +kernel

private theorem at65 : block 370 374 65 2 = [] := by
  decide +kernel

private theorem at67 : block 370 374 67 2 = [] := by
  decide +kernel

private theorem at69 : block 370 374 69 2 = [
    ⟨93,⟨3,4,⟨69,24,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at71 : block 370 374 71 2 = [] := by
  decide +kernel

private theorem at73 : block 370 374 73 2 = [] := by
  decide +kernel

private theorem at75 : block 370 374 75 3 = [
    ⟨124,⟨2,3,⟨76,20,4,1,4,3,7⟩⟩⟩,
    ⟨124,⟨2,3,⟨76,28,3,1,8,2,23⟩⟩⟩] := by
  decide +kernel

private theorem at78 : block 370 374 78 3 = [] := by
  decide +kernel

private theorem at81 : block 370 374 81 3 = [] := by
  decide +kernel

private theorem at84 : block 370 374 84 3 = [] := by
  decide +kernel

private theorem at87 : block 370 374 87 3 = [] := by
  decide +kernel

private theorem at90 : block 370 374 90 4 = [
    ⟨124,⟨2,3,⟨93,31,4,1,31,3,23⟩⟩⟩] := by
  decide +kernel

private theorem at94 : block 370 374 94 4 = [] := by
  decide +kernel

private theorem at98 : block 370 374 98 5 = [] := by
  decide +kernel

private theorem at103 : block 370 374 103 6 = [] := by
  decide +kernel

private theorem at109 : block 370 374 109 8 = [] := by
  decide +kernel

private theorem at117 : block 370 374 117 5 = [] := by
  decide +kernel

theorem corners374 : cornerCases 370 374 = [
    ⟨124,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨93,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩,
    ⟨124,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨93,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩,
    ⟨124,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩,
    ⟨93,⟨3,4,⟨51,18,3,1,3,2,11⟩⟩⟩,
    ⟨124,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩,
    ⟨93,⟨3,4,⟨60,21,3,1,3,2,11⟩⟩⟩,
    ⟨93,⟨3,4,⟨69,24,3,1,3,2,11⟩⟩⟩,
    ⟨124,⟨2,3,⟨76,20,4,1,4,3,7⟩⟩⟩,
    ⟨124,⟨2,3,⟨76,28,3,1,8,2,23⟩⟩⟩,
    ⟨124,⟨2,3,⟨93,31,4,1,31,3,23⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 370 374 0 20 102,
    at0,
    block_add 370 374 20 6 96,
    at20,
    block_add 370 374 26 4 92,
    at26,
    block_add 370 374 30 3 89,
    at30,
    block_add 370 374 33 3 86,
    at33,
    block_add 370 374 36 3 83,
    at36,
    block_add 370 374 39 3 80,
    at39,
    block_add 370 374 42 2 78,
    at42,
    block_add 370 374 44 2 76,
    at44,
    block_add 370 374 46 3 73,
    at46,
    block_add 370 374 49 3 70,
    at49,
    block_add 370 374 52 2 68,
    at52,
    block_add 370 374 54 2 66,
    at54,
    block_add 370 374 56 2 64,
    at56,
    block_add 370 374 58 2 62,
    at58,
    block_add 370 374 60 1 61,
    at60,
    block_add 370 374 61 2 59,
    at61,
    block_add 370 374 63 2 57,
    at63,
    block_add 370 374 65 2 55,
    at65,
    block_add 370 374 67 2 53,
    at67,
    block_add 370 374 69 2 51,
    at69,
    block_add 370 374 71 2 49,
    at71,
    block_add 370 374 73 2 47,
    at73,
    block_add 370 374 75 3 44,
    at75,
    block_add 370 374 78 3 41,
    at78,
    block_add 370 374 81 3 38,
    at81,
    block_add 370 374 84 3 35,
    at84,
    block_add 370 374 87 3 32,
    at87,
    block_add 370 374 90 4 28,
    at90,
    block_add 370 374 94 4 24,
    at94,
    block_add 370 374 98 5 19,
    at98,
    block_add 370 374 103 6 13,
    at103,
    block_add 370 374 109 8 5,
    at109,
    at117]
  rfl

end J2.Sieve

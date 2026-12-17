module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 340 through 344 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem at0 : block 340 344 0 20 = [] := by
  decide +kernel

private theorem at20 : block 340 344 20 6 = [
    ⟨114,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 340 344 26 4 = [
    ⟨68,⟨4,5,⟨28,8,4,1,4,3,5⟩⟩⟩] := by
  decide +kernel

private theorem at30 : block 340 344 30 3 = [] := by
  decide +kernel

private theorem at33 : block 340 344 33 3 = [
    ⟨114,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨85,⟨3,4,⟨35,15,5,2,5,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 340 344 36 3 = [
    ⟨68,⟨3,5,⟨36,12,4,1,12,3,9⟩⟩⟩] := by
  decide +kernel

private theorem at39 : block 340 344 39 3 = [
    ⟨85,⟨3,4,⟨40,10,5,1,10,4,6⟩⟩⟩] := by
  decide +kernel

private theorem at42 : block 340 344 42 2 = [
    ⟨49,⟨6,7,⟨42,7,7,1,7,6,4⟩⟩⟩,
    ⟨114,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 340 344 44 2 = [
    ⟨85,⟨3,4,⟨45,10,5,1,5,4,9⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 340 344 46 3 = [] := by
  decide +kernel

private theorem at49 : block 340 344 49 3 = [
    ⟨114,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at52 : block 340 344 52 2 = [] := by
  decide +kernel

private theorem at54 : block 340 344 54 2 = [] := by
  decide +kernel

private theorem at56 : block 340 344 56 2 = [
    ⟨114,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at58 : block 340 344 58 2 = [] := by
  decide +kernel

private theorem at60 : block 340 344 60 1 = [
    ⟨114,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨114,⟨2,3,⟨60,24,3,1,12,2,20⟩⟩⟩,
    ⟨85,⟨3,4,⟨60,25,5,2,5,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 340 344 61 2 = [] := by
  decide +kernel

private theorem at63 : block 340 344 63 2 = [] := by
  decide +kernel

private theorem at65 : block 340 344 65 2 = [
    ⟨114,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at67 : block 340 344 67 2 = [] := by
  decide +kernel

private theorem at69 : block 340 344 69 2 = [
    ⟨114,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩,
    ⟨85,⟨3,4,⟨70,15,5,1,5,4,9⟩⟩⟩] := by
  decide +kernel

private theorem at71 : block 340 344 71 2 = [] := by
  decide +kernel

private theorem at73 : block 340 344 73 2 = [] := by
  decide +kernel

private theorem at75 : block 340 344 75 3 = [
    ⟨114,⟨2,3,⟨75,27,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at78 : block 340 344 78 3 = [] := by
  decide +kernel

private theorem at81 : block 340 344 81 3 = [] := by
  decide +kernel

private theorem at84 : block 340 344 84 3 = [
    ⟨114,⟨2,3,⟨84,30,3,1,6,2,17⟩⟩⟩,
    ⟨114,⟨2,3,⟨84,30,3,1,6,2,24⟩⟩⟩,
    ⟨114,⟨2,3,⟨84,30,3,1,6,2,26⟩⟩⟩] := by
  decide +kernel

private theorem at87 : block 340 344 87 3 = [] := by
  decide +kernel

private theorem at90 : block 340 344 90 4 = [] := by
  decide +kernel

private theorem at94 : block 340 344 94 4 = [] := by
  decide +kernel

private theorem at98 : block 340 344 98 5 = [] := by
  decide +kernel

private theorem at103 : block 340 344 103 9 = [] := by
  decide +kernel

theorem corners344 : cornerCases 340 344 = [
    ⟨114,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨68,⟨4,5,⟨28,8,4,1,4,3,5⟩⟩⟩,
    ⟨114,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨85,⟨3,4,⟨35,15,5,2,5,3,7⟩⟩⟩,
    ⟨68,⟨3,5,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨85,⟨3,4,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨49,⟨6,7,⟨42,7,7,1,7,6,4⟩⟩⟩,
    ⟨114,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨85,⟨3,4,⟨45,10,5,1,5,4,9⟩⟩⟩,
    ⟨114,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨114,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩,
    ⟨114,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨114,⟨2,3,⟨60,24,3,1,12,2,20⟩⟩⟩,
    ⟨85,⟨3,4,⟨60,25,5,2,5,3,7⟩⟩⟩,
    ⟨114,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩,
    ⟨114,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩,
    ⟨85,⟨3,4,⟨70,15,5,1,5,4,9⟩⟩⟩,
    ⟨114,⟨2,3,⟨75,27,3,1,6,2,17⟩⟩⟩,
    ⟨114,⟨2,3,⟨84,30,3,1,6,2,17⟩⟩⟩,
    ⟨114,⟨2,3,⟨84,30,3,1,6,2,24⟩⟩⟩,
    ⟨114,⟨2,3,⟨84,30,3,1,6,2,26⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 340 344 0 20 92,
    at0,
    block_add 340 344 20 6 86,
    at20,
    block_add 340 344 26 4 82,
    at26,
    block_add 340 344 30 3 79,
    at30,
    block_add 340 344 33 3 76,
    at33,
    block_add 340 344 36 3 73,
    at36,
    block_add 340 344 39 3 70,
    at39,
    block_add 340 344 42 2 68,
    at42,
    block_add 340 344 44 2 66,
    at44,
    block_add 340 344 46 3 63,
    at46,
    block_add 340 344 49 3 60,
    at49,
    block_add 340 344 52 2 58,
    at52,
    block_add 340 344 54 2 56,
    at54,
    block_add 340 344 56 2 54,
    at56,
    block_add 340 344 58 2 52,
    at58,
    block_add 340 344 60 1 51,
    at60,
    block_add 340 344 61 2 49,
    at61,
    block_add 340 344 63 2 47,
    at63,
    block_add 340 344 65 2 45,
    at65,
    block_add 340 344 67 2 43,
    at67,
    block_add 340 344 69 2 41,
    at69,
    block_add 340 344 71 2 39,
    at71,
    block_add 340 344 73 2 37,
    at73,
    block_add 340 344 75 3 34,
    at75,
    block_add 340 344 78 3 31,
    at78,
    block_add 340 344 81 3 28,
    at81,
    block_add 340 344 84 3 25,
    at84,
    block_add 340 344 87 3 22,
    at87,
    block_add 340 344 90 4 18,
    at90,
    block_add 340 344 94 4 14,
    at94,
    block_add 340 344 98 5 9,
    at98,
    at103]
  rfl

end J2.Sieve

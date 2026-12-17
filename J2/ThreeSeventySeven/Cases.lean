module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 375 through 377 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem at0 : block 375 377 0 20 = [] := by
  decide +kernel

private theorem at20 : block 375 377 20 6 = [
    ⟨125,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨75,⟨3,5,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨25,⟨8,15,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨125,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨25,⟨11,15,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨75,⟨3,5,⟨24,9,3,1,3,2,7⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 375 377 26 4 = [] := by
  decide +kernel

private theorem at30 : block 375 377 30 3 = [
    ⟨75,⟨3,5,⟨30,12,3,1,6,2,10⟩⟩⟩] := by
  decide +kernel

private theorem at33 : block 375 377 33 3 = [
    ⟨75,⟨3,5,⟨33,12,3,1,3,2,7⟩⟩⟩,
    ⟨75,⟨2,5,⟨35,15,5,2,5,3,3⟩⟩⟩,
    ⟨75,⟨4,5,⟨35,15,5,2,5,3,4⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 375 377 36 3 = [] := by
  decide +kernel

private theorem at39 : block 375 377 39 3 = [
    ⟨125,⟨2,3,⟨40,10,5,1,10,4,6⟩⟩⟩] := by
  decide +kernel

private theorem at42 : block 375 377 42 2 = [
    ⟨75,⟨3,5,⟨42,15,3,1,3,2,7⟩⟩⟩,
    ⟨75,⟨4,5,⟨42,15,3,1,3,2,14⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 375 377 44 2 = [
    ⟨125,⟨2,3,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨125,⟨2,3,⟨45,10,5,1,5,4,3⟩⟩⟩,
    ⟨125,⟨2,3,⟨45,15,4,1,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 375 377 46 3 = [] := by
  decide +kernel

private theorem at49 : block 375 377 49 3 = [] := by
  decide +kernel

private theorem at52 : block 375 377 52 2 = [] := by
  decide +kernel

private theorem at54 : block 375 377 54 2 = [
    ⟨75,⟨4,5,⟨55,15,5,1,20,4,9⟩⟩⟩,
    ⟨125,⟨2,3,⟨55,25,5,2,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at56 : block 375 377 56 2 = [] := by
  decide +kernel

private theorem at58 : block 375 377 58 2 = [] := by
  decide +kernel

private theorem at60 : block 375 377 60 1 = [
    ⟨75,⟨4,5,⟨60,15,5,1,15,4,6⟩⟩⟩,
    ⟨75,⟨4,5,⟨60,15,5,1,15,4,9⟩⟩⟩,
    ⟨75,⟨3,5,⟨60,15,5,1,15,4,11⟩⟩⟩,
    ⟨75,⟨3,5,⟨60,15,5,1,15,4,12⟩⟩⟩,
    ⟨75,⟨4,5,⟨60,15,5,1,15,4,12⟩⟩⟩,
    ⟨125,⟨2,3,⟨60,25,5,2,5,3,9⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 375 377 61 2 = [] := by
  decide +kernel

private theorem at63 : block 375 377 63 2 = [] := by
  decide +kernel

private theorem at65 : block 375 377 65 2 = [
    ⟨125,⟨2,3,⟨65,20,4,1,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at67 : block 375 377 67 2 = [] := by
  decide +kernel

private theorem at69 : block 375 377 69 2 = [
    ⟨125,⟨2,3,⟨70,15,5,1,5,4,2⟩⟩⟩,
    ⟨125,⟨2,3,⟨70,15,5,1,5,4,3⟩⟩⟩] := by
  decide +kernel

private theorem at71 : block 375 377 71 2 = [] := by
  decide +kernel

private theorem at73 : block 375 377 73 2 = [] := by
  decide +kernel

private theorem at75 : block 375 377 75 3 = [] := by
  decide +kernel

private theorem at78 : block 375 377 78 3 = [] := by
  decide +kernel

private theorem at81 : block 375 377 81 3 = [] := by
  decide +kernel

private theorem at84 : block 375 377 84 3 = [
    ⟨125,⟨2,3,⟨85,25,4,1,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at87 : block 375 377 87 3 = [] := by
  decide +kernel

private theorem at90 : block 375 377 90 4 = [] := by
  decide +kernel

private theorem at94 : block 375 377 94 4 = [] := by
  decide +kernel

private theorem at98 : block 375 377 98 5 = [
    ⟨125,⟨2,3,⟨100,25,5,1,25,4,10⟩⟩⟩,
    ⟨125,⟨2,3,⟨100,25,5,1,25,4,15⟩⟩⟩,
    ⟨125,⟨2,3,⟨100,25,5,1,25,4,20⟩⟩⟩] := by
  decide +kernel

private theorem at103 : block 375 377 103 6 = [] := by
  decide +kernel

private theorem at109 : block 375 377 109 8 = [] := by
  decide +kernel

private theorem at117 : block 375 377 117 6 = [] := by
  decide +kernel

theorem corners377 : cornerCases 375 377 = [
    ⟨125,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨75,⟨3,5,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨25,⟨8,15,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨125,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨25,⟨11,15,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨75,⟨3,5,⟨24,9,3,1,3,2,7⟩⟩⟩,
    ⟨75,⟨3,5,⟨30,12,3,1,6,2,10⟩⟩⟩,
    ⟨75,⟨3,5,⟨33,12,3,1,3,2,7⟩⟩⟩,
    ⟨75,⟨2,5,⟨35,15,5,2,5,3,3⟩⟩⟩,
    ⟨75,⟨4,5,⟨35,15,5,2,5,3,4⟩⟩⟩,
    ⟨125,⟨2,3,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨75,⟨3,5,⟨42,15,3,1,3,2,7⟩⟩⟩,
    ⟨75,⟨4,5,⟨42,15,3,1,3,2,14⟩⟩⟩,
    ⟨125,⟨2,3,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨125,⟨2,3,⟨45,10,5,1,5,4,3⟩⟩⟩,
    ⟨125,⟨2,3,⟨45,15,4,1,15,3,11⟩⟩⟩,
    ⟨75,⟨4,5,⟨55,15,5,1,20,4,9⟩⟩⟩,
    ⟨125,⟨2,3,⟨55,25,5,2,15,3,11⟩⟩⟩,
    ⟨75,⟨4,5,⟨60,15,5,1,15,4,6⟩⟩⟩,
    ⟨75,⟨4,5,⟨60,15,5,1,15,4,9⟩⟩⟩,
    ⟨75,⟨3,5,⟨60,15,5,1,15,4,11⟩⟩⟩,
    ⟨75,⟨3,5,⟨60,15,5,1,15,4,12⟩⟩⟩,
    ⟨75,⟨4,5,⟨60,15,5,1,15,4,12⟩⟩⟩,
    ⟨125,⟨2,3,⟨60,25,5,2,5,3,9⟩⟩⟩,
    ⟨125,⟨2,3,⟨65,20,4,1,15,3,11⟩⟩⟩,
    ⟨125,⟨2,3,⟨70,15,5,1,5,4,2⟩⟩⟩,
    ⟨125,⟨2,3,⟨70,15,5,1,5,4,3⟩⟩⟩,
    ⟨125,⟨2,3,⟨85,25,4,1,15,3,11⟩⟩⟩,
    ⟨125,⟨2,3,⟨100,25,5,1,25,4,10⟩⟩⟩,
    ⟨125,⟨2,3,⟨100,25,5,1,25,4,15⟩⟩⟩,
    ⟨125,⟨2,3,⟨100,25,5,1,25,4,20⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 375 377 0 20 103,
    at0,
    block_add 375 377 20 6 97,
    at20,
    block_add 375 377 26 4 93,
    at26,
    block_add 375 377 30 3 90,
    at30,
    block_add 375 377 33 3 87,
    at33,
    block_add 375 377 36 3 84,
    at36,
    block_add 375 377 39 3 81,
    at39,
    block_add 375 377 42 2 79,
    at42,
    block_add 375 377 44 2 77,
    at44,
    block_add 375 377 46 3 74,
    at46,
    block_add 375 377 49 3 71,
    at49,
    block_add 375 377 52 2 69,
    at52,
    block_add 375 377 54 2 67,
    at54,
    block_add 375 377 56 2 65,
    at56,
    block_add 375 377 58 2 63,
    at58,
    block_add 375 377 60 1 62,
    at60,
    block_add 375 377 61 2 60,
    at61,
    block_add 375 377 63 2 58,
    at63,
    block_add 375 377 65 2 56,
    at65,
    block_add 375 377 67 2 54,
    at67,
    block_add 375 377 69 2 52,
    at69,
    block_add 375 377 71 2 50,
    at71,
    block_add 375 377 73 2 48,
    at73,
    block_add 375 377 75 3 45,
    at75,
    block_add 375 377 78 3 42,
    at78,
    block_add 375 377 81 3 39,
    at81,
    block_add 375 377 84 3 36,
    at84,
    block_add 375 377 87 3 33,
    at87,
    block_add 375 377 90 4 29,
    at90,
    block_add 375 377 94 4 25,
    at94,
    block_add 375 377 98 5 20,
    at98,
    block_add 375 377 103 6 14,
    at103,
    block_add 375 377 109 8 6,
    at109,
    at117]
  rfl

end J2.Sieve

module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 361 through 369 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem at0 : block 361 369 0 20 = [
    ⟨92,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨52,⟨5,7,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨33,⟨3,11,⟨15,6,3,1,3,2,4⟩⟩⟩] := by
  decide +kernel

private theorem at20 : block 361 369 20 6 = [
    ⟨28,⟨7,13,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨33,⟨3,11,⟨24,9,3,1,3,2,4⟩⟩⟩,
    ⟨123,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨33,⟨7,11,⟨24,9,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 361 369 26 4 = [
    ⟨92,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩] := by
  decide +kernel

private theorem at30 : block 361 369 30 3 = [] := by
  decide +kernel

private theorem at33 : block 361 369 33 3 = [
    ⟨121,⟨2,3,⟨33,11,4,1,11,3,8⟩⟩⟩,
    ⟨123,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 361 369 36 3 = [] := by
  decide +kernel

private theorem at39 : block 361 369 39 3 = [
    ⟨52,⟨5,7,⟨39,13,13,4,13,9,3⟩⟩⟩] := by
  decide +kernel

private theorem at42 : block 361 369 42 2 = [
    ⟨123,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 361 369 44 2 = [
    ⟨92,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 361 369 46 3 = [] := by
  decide +kernel

private theorem at49 : block 361 369 49 3 = [
    ⟨123,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at52 : block 361 369 52 2 = [] := by
  decide +kernel

private theorem at54 : block 361 369 54 2 = [] := by
  decide +kernel

private theorem at56 : block 361 369 56 2 = [
    ⟨123,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at58 : block 361 369 58 2 = [] := by
  decide +kernel

private theorem at60 : block 361 369 60 1 = [
    ⟨123,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 361 369 61 2 = [] := by
  decide +kernel

private theorem at63 : block 361 369 63 2 = [
    ⟨91,⟨3,4,⟨63,28,7,3,7,4,3⟩⟩⟩,
    ⟨91,⟨3,4,⟨63,28,7,3,7,4,4⟩⟩⟩] := by
  decide +kernel

private theorem at65 : block 361 369 65 2 = [
    ⟨123,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at67 : block 361 369 67 2 = [] := by
  decide +kernel

private theorem at69 : block 361 369 69 2 = [
    ⟨123,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at71 : block 361 369 71 2 = [] := by
  decide +kernel

private theorem at73 : block 361 369 73 2 = [] := by
  decide +kernel

private theorem at75 : block 361 369 75 3 = [
    ⟨123,⟨2,3,⟨75,27,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at78 : block 361 369 78 3 = [
    ⟨91,⟨3,4,⟨78,13,13,2,13,11,3⟩⟩⟩,
    ⟨123,⟨2,3,⟨78,27,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at81 : block 361 369 81 3 = [] := by
  decide +kernel

private theorem at84 : block 361 369 84 3 = [] := by
  decide +kernel

private theorem at87 : block 361 369 87 3 = [
    ⟨121,⟨2,3,⟨88,33,11,4,11,7,2⟩⟩⟩,
    ⟨121,⟨2,3,⟨88,33,11,4,11,7,5⟩⟩⟩] := by
  decide +kernel

private theorem at90 : block 361 369 90 4 = [] := by
  decide +kernel

private theorem at94 : block 361 369 94 4 = [] := by
  decide +kernel

private theorem at98 : block 361 369 98 5 = [] := by
  decide +kernel

private theorem at103 : block 361 369 103 6 = [] := by
  decide +kernel

private theorem at109 : block 361 369 109 8 = [
    ⟨121,⟨2,3,⟨110,11,11,1,11,10,2⟩⟩⟩] := by
  decide +kernel

private theorem at117 : block 361 369 117 4 = [] := by
  decide +kernel

theorem corners369 : cornerCases 361 369 = [
    ⟨92,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨52,⟨5,7,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨33,⟨3,11,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨28,⟨7,13,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨33,⟨3,11,⟨24,9,3,1,3,2,4⟩⟩⟩,
    ⟨123,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨33,⟨7,11,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨92,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨121,⟨2,3,⟨33,11,4,1,11,3,8⟩⟩⟩,
    ⟨123,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨52,⟨5,7,⟨39,13,13,4,13,9,3⟩⟩⟩,
    ⟨123,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨92,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩,
    ⟨123,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨123,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩,
    ⟨123,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨91,⟨3,4,⟨63,28,7,3,7,4,3⟩⟩⟩,
    ⟨91,⟨3,4,⟨63,28,7,3,7,4,4⟩⟩⟩,
    ⟨123,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩,
    ⟨123,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩,
    ⟨123,⟨2,3,⟨75,27,3,1,6,2,17⟩⟩⟩,
    ⟨91,⟨3,4,⟨78,13,13,2,13,11,3⟩⟩⟩,
    ⟨123,⟨2,3,⟨78,27,3,1,3,2,8⟩⟩⟩,
    ⟨121,⟨2,3,⟨88,33,11,4,11,7,2⟩⟩⟩,
    ⟨121,⟨2,3,⟨88,33,11,4,11,7,5⟩⟩⟩,
    ⟨121,⟨2,3,⟨110,11,11,1,11,10,2⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 361 369 0 20 101,
    at0,
    block_add 361 369 20 6 95,
    at20,
    block_add 361 369 26 4 91,
    at26,
    block_add 361 369 30 3 88,
    at30,
    block_add 361 369 33 3 85,
    at33,
    block_add 361 369 36 3 82,
    at36,
    block_add 361 369 39 3 79,
    at39,
    block_add 361 369 42 2 77,
    at42,
    block_add 361 369 44 2 75,
    at44,
    block_add 361 369 46 3 72,
    at46,
    block_add 361 369 49 3 69,
    at49,
    block_add 361 369 52 2 67,
    at52,
    block_add 361 369 54 2 65,
    at54,
    block_add 361 369 56 2 63,
    at56,
    block_add 361 369 58 2 61,
    at58,
    block_add 361 369 60 1 60,
    at60,
    block_add 361 369 61 2 58,
    at61,
    block_add 361 369 63 2 56,
    at63,
    block_add 361 369 65 2 54,
    at65,
    block_add 361 369 67 2 52,
    at67,
    block_add 361 369 69 2 50,
    at69,
    block_add 361 369 71 2 48,
    at71,
    block_add 361 369 73 2 46,
    at73,
    block_add 361 369 75 3 43,
    at75,
    block_add 361 369 78 3 40,
    at78,
    block_add 361 369 81 3 37,
    at81,
    block_add 361 369 84 3 34,
    at84,
    block_add 361 369 87 3 31,
    at87,
    block_add 361 369 90 4 27,
    at90,
    block_add 361 369 94 4 23,
    at94,
    block_add 361 369 98 5 18,
    at98,
    block_add 361 369 103 6 12,
    at103,
    block_add 361 369 109 8 4,
    at109,
    at117]
  rfl

end J2.Sieve

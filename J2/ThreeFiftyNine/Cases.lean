module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 350 through 359 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem at0 : block 350 359 0 20 = [
    ⟨88,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨16,⟨15,22,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨51,⟨2,7,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨51,⟨3,7,⟨15,6,3,1,3,2,5⟩⟩⟩,
    ⟨21,⟨7,17,⟨15,6,3,1,3,2,5⟩⟩⟩] := by
  decide +kernel

private theorem at20 : block 350 359 20 6 = [
    ⟨70,⟨3,5,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨119,⟨2,3,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨70,⟨3,5,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨70,⟨2,5,⟨21,7,7,2,7,5,3⟩⟩⟩,
    ⟨88,⟨3,4,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨32,⟨3,11,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨51,⟨2,7,⟨24,9,3,1,3,2,4⟩⟩⟩,
    ⟨51,⟨3,7,⟨24,9,3,1,3,2,5⟩⟩⟩,
    ⟨117,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 350 359 26 4 = [
    ⟨88,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩] := by
  decide +kernel

private theorem at30 : block 350 359 30 3 = [] := by
  decide +kernel

private theorem at33 : block 350 359 33 3 = [
    ⟨117,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨119,⟨2,3,⟨35,7,7,1,14,6,5⟩⟩⟩,
    ⟨70,⟨2,5,⟨35,15,5,2,5,3,3⟩⟩⟩,
    ⟨70,⟨4,5,⟨35,15,5,2,5,3,4⟩⟩⟩,
    ⟨119,⟨2,3,⟨35,21,7,4,7,3,5⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 350 359 36 3 = [
    ⟨117,⟨2,3,⟨36,9,9,2,9,7,4⟩⟩⟩] := by
  decide +kernel

private theorem at39 : block 350 359 39 3 = [
    ⟨117,⟨2,3,⟨39,13,13,4,13,9,3⟩⟩⟩,
    ⟨70,⟨2,5,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨70,⟨4,5,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨2,7,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨3,7,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨5,7,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨70,⟨2,5,⟨40,10,5,1,10,4,8⟩⟩⟩,
    ⟨70,⟨4,5,⟨40,10,5,1,10,4,8⟩⟩⟩,
    ⟨88,⟨3,4,⟨40,16,8,3,8,5,5⟩⟩⟩] := by
  decide +kernel

private theorem at42 : block 350 359 42 2 = [
    ⟨119,⟨2,3,⟨42,7,7,1,7,6,6⟩⟩⟩,
    ⟨117,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 350 359 44 2 = [
    ⟨88,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩,
    ⟨70,⟨3,5,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨70,⟨2,5,⟨45,10,5,1,5,4,9⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 350 359 46 3 = [] := by
  decide +kernel

private theorem at49 : block 350 359 49 3 = [
    ⟨117,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at52 : block 350 359 52 2 = [] := by
  decide +kernel

private theorem at54 : block 350 359 54 2 = [
    ⟨70,⟨4,5,⟨55,15,5,1,20,4,9⟩⟩⟩] := by
  decide +kernel

private theorem at56 : block 350 359 56 2 = [
    ⟨119,⟨2,3,⟨56,14,5,1,14,4,9⟩⟩⟩,
    ⟨88,⟨3,4,⟨56,32,2,1,8,1,28⟩⟩⟩,
    ⟨117,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at58 : block 350 359 58 2 = [] := by
  decide +kernel

private theorem at60 : block 350 359 60 1 = [
    ⟨117,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 350 359 61 2 = [] := by
  decide +kernel

private theorem at63 : block 350 359 63 2 = [] := by
  decide +kernel

private theorem at65 : block 350 359 65 2 = [
    ⟨117,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at67 : block 350 359 67 2 = [] := by
  decide +kernel

private theorem at69 : block 350 359 69 2 = [
    ⟨117,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at71 : block 350 359 71 2 = [] := by
  decide +kernel

private theorem at73 : block 350 359 73 2 = [] := by
  decide +kernel

private theorem at75 : block 350 359 75 3 = [
    ⟨117,⟨2,3,⟨75,27,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at78 : block 350 359 78 3 = [
    ⟨117,⟨2,3,⟨78,27,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at81 : block 350 359 81 3 = [] := by
  decide +kernel

private theorem at84 : block 350 359 84 3 = [] := by
  decide +kernel

private theorem at87 : block 350 359 87 3 = [
    ⟨117,⟨2,3,⟨87,30,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at90 : block 350 359 90 4 = [] := by
  decide +kernel

private theorem at94 : block 350 359 94 4 = [] := by
  decide +kernel

private theorem at98 : block 350 359 98 5 = [] := by
  decide +kernel

private theorem at103 : block 350 359 103 6 = [] := by
  decide +kernel

private theorem at109 : block 350 359 109 8 = [] := by
  decide +kernel

theorem corners359 : cornerCases 350 359 = [
    ⟨88,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨16,⟨15,22,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨51,⟨2,7,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨51,⟨3,7,⟨15,6,3,1,3,2,5⟩⟩⟩,
    ⟨21,⟨7,17,⟨15,6,3,1,3,2,5⟩⟩⟩,
    ⟨70,⟨3,5,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨119,⟨2,3,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨70,⟨3,5,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨70,⟨2,5,⟨21,7,7,2,7,5,3⟩⟩⟩,
    ⟨88,⟨3,4,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨32,⟨3,11,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨51,⟨2,7,⟨24,9,3,1,3,2,4⟩⟩⟩,
    ⟨51,⟨3,7,⟨24,9,3,1,3,2,5⟩⟩⟩,
    ⟨117,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨88,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨117,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨119,⟨2,3,⟨35,7,7,1,14,6,5⟩⟩⟩,
    ⟨70,⟨2,5,⟨35,15,5,2,5,3,3⟩⟩⟩,
    ⟨70,⟨4,5,⟨35,15,5,2,5,3,4⟩⟩⟩,
    ⟨119,⟨2,3,⟨35,21,7,4,7,3,5⟩⟩⟩,
    ⟨117,⟨2,3,⟨36,9,9,2,9,7,4⟩⟩⟩,
    ⟨117,⟨2,3,⟨39,13,13,4,13,9,3⟩⟩⟩,
    ⟨70,⟨2,5,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨70,⟨4,5,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨2,7,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨3,7,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨5,7,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨70,⟨2,5,⟨40,10,5,1,10,4,8⟩⟩⟩,
    ⟨70,⟨4,5,⟨40,10,5,1,10,4,8⟩⟩⟩,
    ⟨88,⟨3,4,⟨40,16,8,3,8,5,5⟩⟩⟩,
    ⟨119,⟨2,3,⟨42,7,7,1,7,6,6⟩⟩⟩,
    ⟨117,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨88,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩,
    ⟨70,⟨3,5,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨70,⟨2,5,⟨45,10,5,1,5,4,9⟩⟩⟩,
    ⟨117,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨70,⟨4,5,⟨55,15,5,1,20,4,9⟩⟩⟩,
    ⟨119,⟨2,3,⟨56,14,5,1,14,4,9⟩⟩⟩,
    ⟨88,⟨3,4,⟨56,32,2,1,8,1,28⟩⟩⟩,
    ⟨117,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩,
    ⟨117,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨117,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩,
    ⟨117,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩,
    ⟨117,⟨2,3,⟨75,27,3,1,6,2,17⟩⟩⟩,
    ⟨117,⟨2,3,⟨78,27,3,1,3,2,8⟩⟩⟩,
    ⟨117,⟨2,3,⟨87,30,3,1,3,2,8⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 350 359 0 20 97,
    at0,
    block_add 350 359 20 6 91,
    at20,
    block_add 350 359 26 4 87,
    at26,
    block_add 350 359 30 3 84,
    at30,
    block_add 350 359 33 3 81,
    at33,
    block_add 350 359 36 3 78,
    at36,
    block_add 350 359 39 3 75,
    at39,
    block_add 350 359 42 2 73,
    at42,
    block_add 350 359 44 2 71,
    at44,
    block_add 350 359 46 3 68,
    at46,
    block_add 350 359 49 3 65,
    at49,
    block_add 350 359 52 2 63,
    at52,
    block_add 350 359 54 2 61,
    at54,
    block_add 350 359 56 2 59,
    at56,
    block_add 350 359 58 2 57,
    at58,
    block_add 350 359 60 1 56,
    at60,
    block_add 350 359 61 2 54,
    at61,
    block_add 350 359 63 2 52,
    at63,
    block_add 350 359 65 2 50,
    at65,
    block_add 350 359 67 2 48,
    at67,
    block_add 350 359 69 2 46,
    at69,
    block_add 350 359 71 2 44,
    at71,
    block_add 350 359 73 2 42,
    at73,
    block_add 350 359 75 3 39,
    at75,
    block_add 350 359 78 3 36,
    at78,
    block_add 350 359 81 3 33,
    at81,
    block_add 350 359 84 3 30,
    at84,
    block_add 350 359 87 3 27,
    at87,
    block_add 350 359 90 4 23,
    at90,
    block_add 350 359 94 4 19,
    at94,
    block_add 350 359 98 5 14,
    at98,
    block_add 350 359 103 6 8,
    at103,
    at109]
  rfl

end J2.Sieve

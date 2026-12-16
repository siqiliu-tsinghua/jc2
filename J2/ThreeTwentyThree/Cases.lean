module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 320 through 323 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false

private theorem at0 : block 320 323 0 20 = [
    ⟨80,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩] := by
  decide +kernel

private theorem at20 : block 320 323 20 6 = [
    ⟨80,⟨3,4,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨32,⟨7,10,⟨24,8,4,1,8,3,6⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 320 323 26 4 = [
    ⟨80,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨64,⟨4,5,⟨28,8,4,1,4,3,5⟩⟩⟩] := by
  decide +kernel

private theorem at30 : block 320 323 30 3 = [
    ⟨40,⟨7,8,⟨30,10,10,3,10,7,3⟩⟩⟩] := by
  decide +kernel

private theorem at33 : block 320 323 33 3 = [
    ⟨80,⟨3,4,⟨35,15,5,2,5,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 320 323 36 3 = [] := by
  decide +kernel

private theorem at39 : block 320 323 39 3 = [
    ⟨80,⟨3,4,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨64,⟨2,5,⟨40,16,3,1,8,2,13⟩⟩⟩,
    ⟨80,⟨3,4,⟨40,16,8,3,8,5,5⟩⟩⟩,
    ⟨64,⟨2,5,⟨40,16,8,3,8,5,5⟩⟩⟩] := by
  decide +kernel

private theorem at42 : block 320 323 42 2 = [] := by
  decide +kernel

private theorem at44 : block 320 323 44 2 = [
    ⟨80,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩,
    ⟨80,⟨3,4,⟨45,10,5,1,5,4,9⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 320 323 46 3 = [
    ⟨64,⟨3,5,⟨48,16,4,1,16,3,10⟩⟩⟩,
    ⟨64,⟨2,5,⟨48,16,4,1,16,3,12⟩⟩⟩,
    ⟨64,⟨3,5,⟨48,16,16,5,16,11,2⟩⟩⟩] := by
  decide +kernel

private theorem at49 : block 320 323 49 3 = [] := by
  decide +kernel

private theorem at52 : block 320 323 52 2 = [] := by
  decide +kernel

private theorem at54 : block 320 323 54 2 = [] := by
  decide +kernel

private theorem at56 : block 320 323 56 2 = [
    ⟨64,⟨3,5,⟨56,8,8,1,8,7,2⟩⟩⟩,
    ⟨64,⟨4,5,⟨56,8,8,1,8,7,3⟩⟩⟩,
    ⟨80,⟨3,4,⟨56,16,4,1,8,3,6⟩⟩⟩,
    ⟨80,⟨3,4,⟨56,16,4,1,8,3,12⟩⟩⟩,
    ⟨80,⟨3,4,⟨56,16,4,1,8,3,14⟩⟩⟩] := by
  decide +kernel

private theorem at58 : block 320 323 58 2 = [] := by
  decide +kernel

private theorem at60 : block 320 323 60 1 = [
    ⟨80,⟨3,4,⟨60,16,4,1,4,3,3⟩⟩⟩,
    ⟨80,⟨3,4,⟨60,20,5,1,40,4,12⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 320 323 61 2 = [] := by
  decide +kernel

private theorem at63 : block 320 323 63 3 = [] := by
  decide +kernel

private theorem at66 : block 320 323 66 2 = [] := by
  decide +kernel

private theorem at68 : block 320 323 68 2 = [] := by
  decide +kernel

private theorem at70 : block 320 323 70 4 = [] := by
  decide +kernel

private theorem at74 : block 320 323 74 6 = [] := by
  decide +kernel

private theorem at80 : block 320 323 80 6 = [] := by
  decide +kernel

private theorem at86 : block 320 323 86 6 = [] := by
  decide +kernel

private theorem at92 : block 320 323 92 13 = [] := by
  decide +kernel

theorem corners323 : cornerCases 320 323 = [
    ⟨80,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨80,⟨3,4,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨32,⟨7,10,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨80,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨64,⟨4,5,⟨28,8,4,1,4,3,5⟩⟩⟩,
    ⟨40,⟨7,8,⟨30,10,10,3,10,7,3⟩⟩⟩,
    ⟨80,⟨3,4,⟨35,15,5,2,5,3,7⟩⟩⟩,
    ⟨80,⟨3,4,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨64,⟨2,5,⟨40,16,3,1,8,2,13⟩⟩⟩,
    ⟨80,⟨3,4,⟨40,16,8,3,8,5,5⟩⟩⟩,
    ⟨64,⟨2,5,⟨40,16,8,3,8,5,5⟩⟩⟩,
    ⟨80,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩,
    ⟨80,⟨3,4,⟨45,10,5,1,5,4,9⟩⟩⟩,
    ⟨64,⟨3,5,⟨48,16,4,1,16,3,10⟩⟩⟩,
    ⟨64,⟨2,5,⟨48,16,4,1,16,3,12⟩⟩⟩,
    ⟨64,⟨3,5,⟨48,16,16,5,16,11,2⟩⟩⟩,
    ⟨64,⟨3,5,⟨56,8,8,1,8,7,2⟩⟩⟩,
    ⟨64,⟨4,5,⟨56,8,8,1,8,7,3⟩⟩⟩,
    ⟨80,⟨3,4,⟨56,16,4,1,8,3,6⟩⟩⟩,
    ⟨80,⟨3,4,⟨56,16,4,1,8,3,12⟩⟩⟩,
    ⟨80,⟨3,4,⟨56,16,4,1,8,3,14⟩⟩⟩,
    ⟨80,⟨3,4,⟨60,16,4,1,4,3,3⟩⟩⟩,
    ⟨80,⟨3,4,⟨60,20,5,1,40,4,12⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 320 323 0 20 85,
    at0,
    block_add 320 323 20 6 79,
    at20,
    block_add 320 323 26 4 75,
    at26,
    block_add 320 323 30 3 72,
    at30,
    block_add 320 323 33 3 69,
    at33,
    block_add 320 323 36 3 66,
    at36,
    block_add 320 323 39 3 63,
    at39,
    block_add 320 323 42 2 61,
    at42,
    block_add 320 323 44 2 59,
    at44,
    block_add 320 323 46 3 56,
    at46,
    block_add 320 323 49 3 53,
    at49,
    block_add 320 323 52 2 51,
    at52,
    block_add 320 323 54 2 49,
    at54,
    block_add 320 323 56 2 47,
    at56,
    block_add 320 323 58 2 45,
    at58,
    block_add 320 323 60 1 44,
    at60,
    block_add 320 323 61 2 42,
    at61,
    block_add 320 323 63 3 39,
    at63,
    block_add 320 323 66 2 37,
    at66,
    block_add 320 323 68 2 35,
    at68,
    block_add 320 323 70 4 31,
    at70,
    block_add 320 323 74 6 25,
    at74,
    block_add 320 323 80 6 19,
    at80,
    block_add 320 323 86 6 13,
    at86,
    at92]
  rfl

end J2.Sieve

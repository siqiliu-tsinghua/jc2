module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 312 through 314 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false

private theorem at0 : block 312 314 0 20 = [] := by
  decide +kernel

private theorem at20 : block 312 314 20 6 = [] := by
  decide +kernel

private theorem at26 : block 312 314 26 4 = [
    ⟨104,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at30 : block 312 314 30 3 = [] := by
  decide +kernel

private theorem at33 : block 312 314 33 3 = [
    ⟨78,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 312 314 36 3 = [
    ⟨104,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩] := by
  decide +kernel

private theorem at39 : block 312 314 39 3 = [
    ⟨104,⟨2,3,⟨40,16,8,3,8,5,3⟩⟩⟩] := by
  decide +kernel

private theorem at42 : block 312 314 42 2 = [
    ⟨78,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 312 314 44 2 = [
    ⟨104,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 312 314 46 3 = [] := by
  decide +kernel

private theorem at49 : block 312 314 49 3 = [] := by
  decide +kernel

private theorem at52 : block 312 314 52 2 = [] := by
  decide +kernel

private theorem at54 : block 312 314 54 2 = [] := by
  decide +kernel

private theorem at56 : block 312 314 56 2 = [] := by
  decide +kernel

private theorem at58 : block 312 314 58 2 = [] := by
  decide +kernel

private theorem at60 : block 312 314 60 1 = [
    ⟨104,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 312 314 61 2 = [] := by
  decide +kernel

private theorem at63 : block 312 314 63 3 = [
    ⟨104,⟨2,3,⟨65,26,13,5,13,8,2⟩⟩⟩,
    ⟨104,⟨2,3,⟨65,26,13,5,13,8,4⟩⟩⟩] := by
  decide +kernel

private theorem at66 : block 312 314 66 2 = [] := by
  decide +kernel

private theorem at68 : block 312 314 68 2 = [] := by
  decide +kernel

private theorem at70 : block 312 314 70 4 = [] := by
  decide +kernel

private theorem at74 : block 312 314 74 6 = [
    ⟨104,⟨2,3,⟨76,28,3,1,8,2,23⟩⟩⟩,
    ⟨104,⟨2,3,⟨78,26,13,4,26,9,6⟩⟩⟩] := by
  decide +kernel

private theorem at80 : block 312 314 80 6 = [] := by
  decide +kernel

private theorem at86 : block 312 314 86 6 = [] := by
  decide +kernel

private theorem at92 : block 312 314 92 10 = [] := by
  decide +kernel

theorem corners314 : cornerCases 312 314 = [
    ⟨104,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨78,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩,
    ⟨104,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨104,⟨2,3,⟨40,16,8,3,8,5,3⟩⟩⟩,
    ⟨78,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩,
    ⟨104,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩,
    ⟨104,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩,
    ⟨104,⟨2,3,⟨65,26,13,5,13,8,2⟩⟩⟩,
    ⟨104,⟨2,3,⟨65,26,13,5,13,8,4⟩⟩⟩,
    ⟨104,⟨2,3,⟨76,28,3,1,8,2,23⟩⟩⟩,
    ⟨104,⟨2,3,⟨78,26,13,4,26,9,6⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 312 314 0 20 82,
    at0,
    block_add 312 314 20 6 76,
    at20,
    block_add 312 314 26 4 72,
    at26,
    block_add 312 314 30 3 69,
    at30,
    block_add 312 314 33 3 66,
    at33,
    block_add 312 314 36 3 63,
    at36,
    block_add 312 314 39 3 60,
    at39,
    block_add 312 314 42 2 58,
    at42,
    block_add 312 314 44 2 56,
    at44,
    block_add 312 314 46 3 53,
    at46,
    block_add 312 314 49 3 50,
    at49,
    block_add 312 314 52 2 48,
    at52,
    block_add 312 314 54 2 46,
    at54,
    block_add 312 314 56 2 44,
    at56,
    block_add 312 314 58 2 42,
    at58,
    block_add 312 314 60 1 41,
    at60,
    block_add 312 314 61 2 39,
    at61,
    block_add 312 314 63 3 36,
    at63,
    block_add 312 314 66 2 34,
    at66,
    block_add 312 314 68 2 32,
    at68,
    block_add 312 314 70 4 28,
    at70,
    block_add 312 314 74 6 22,
    at74,
    block_add 312 314 80 6 16,
    at80,
    block_add 312 314 86 6 10,
    at86,
    at92]
  rfl

end J2.Sieve

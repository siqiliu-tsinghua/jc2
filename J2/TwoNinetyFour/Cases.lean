module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 294 through 294 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false

private theorem at0 : block 294 294 0 20 = [
    ⟨42,⟨2,7,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨42,⟨3,7,⟨15,6,3,1,3,2,5⟩⟩⟩] := by
  decide +kernel

private theorem at20 : block 294 294 20 6 = [
    ⟨98,⟨2,3,⟨21,7,7,2,7,5,2⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 294 294 26 4 = [] := by
  decide +kernel

private theorem at30 : block 294 294 30 3 = [] := by
  decide +kernel

private theorem at33 : block 294 294 33 3 = [
    ⟨42,⟨2,7,⟨35,7,7,1,14,6,4⟩⟩⟩,
    ⟨98,⟨2,3,⟨35,7,7,1,14,6,5⟩⟩⟩,
    ⟨98,⟨2,3,⟨35,21,7,4,7,3,5⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 294 294 36 3 = [] := by
  decide +kernel

private theorem at39 : block 294 294 39 3 = [] := by
  decide +kernel

private theorem at42 : block 294 294 42 2 = [] := by
  decide +kernel

private theorem at44 : block 294 294 44 2 = [] := by
  decide +kernel

private theorem at46 : block 294 294 46 3 = [] := by
  decide +kernel

private theorem at49 : block 294 294 49 3 = [] := by
  decide +kernel

private theorem at52 : block 294 294 52 2 = [] := by
  decide +kernel

private theorem at54 : block 294 294 54 2 = [] := by
  decide +kernel

private theorem at56 : block 294 294 56 2 = [
    ⟨98,⟨2,3,⟨56,14,5,1,14,4,9⟩⟩⟩] := by
  decide +kernel

private theorem at58 : block 294 294 58 2 = [] := by
  decide +kernel

private theorem at60 : block 294 294 60 1 = [] := by
  decide +kernel

private theorem at61 : block 294 294 61 2 = [] := by
  decide +kernel

private theorem at63 : block 294 294 63 3 = [] := by
  decide +kernel

private theorem at66 : block 294 294 66 2 = [] := by
  decide +kernel

private theorem at68 : block 294 294 68 2 = [] := by
  decide +kernel

private theorem at70 : block 294 294 70 4 = [] := by
  decide +kernel

private theorem at74 : block 294 294 74 6 = [] := by
  decide +kernel

private theorem at80 : block 294 294 80 6 = [
    ⟨98,⟨2,3,⟨84,14,7,1,14,6,5⟩⟩⟩] := by
  decide +kernel

private theorem at86 : block 294 294 86 10 = [] := by
  decide +kernel

theorem corners294 : cornerCases 294 294 = [
    ⟨42,⟨2,7,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨42,⟨3,7,⟨15,6,3,1,3,2,5⟩⟩⟩,
    ⟨98,⟨2,3,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨42,⟨2,7,⟨35,7,7,1,14,6,4⟩⟩⟩,
    ⟨98,⟨2,3,⟨35,7,7,1,14,6,5⟩⟩⟩,
    ⟨98,⟨2,3,⟨35,21,7,4,7,3,5⟩⟩⟩,
    ⟨98,⟨2,3,⟨56,14,5,1,14,4,9⟩⟩⟩,
    ⟨98,⟨2,3,⟨84,14,7,1,14,6,5⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 294 294 0 20 76,
    at0,
    block_add 294 294 20 6 70,
    at20,
    block_add 294 294 26 4 66,
    at26,
    block_add 294 294 30 3 63,
    at30,
    block_add 294 294 33 3 60,
    at33,
    block_add 294 294 36 3 57,
    at36,
    block_add 294 294 39 3 54,
    at39,
    block_add 294 294 42 2 52,
    at42,
    block_add 294 294 44 2 50,
    at44,
    block_add 294 294 46 3 47,
    at46,
    block_add 294 294 49 3 44,
    at49,
    block_add 294 294 52 2 42,
    at52,
    block_add 294 294 54 2 40,
    at54,
    block_add 294 294 56 2 38,
    at56,
    block_add 294 294 58 2 36,
    at58,
    block_add 294 294 60 1 35,
    at60,
    block_add 294 294 61 2 33,
    at61,
    block_add 294 294 63 3 30,
    at63,
    block_add 294 294 66 2 28,
    at66,
    block_add 294 294 68 2 26,
    at68,
    block_add 294 294 70 4 22,
    at70,
    block_add 294 294 74 6 16,
    at74,
    block_add 294 294 80 6 10,
    at80,
    at86]
  rfl

end J2.Sieve

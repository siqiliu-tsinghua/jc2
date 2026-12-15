module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 295 through 299 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false

private theorem at0 : block 295 299 0 20 = [] := by
  decide +kernel

private theorem at20 : block 295 299 20 6 = [
    ⟨99,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 295 299 26 4 = [] := by
  decide +kernel

private theorem at30 : block 295 299 30 3 = [] := by
  decide +kernel

private theorem at33 : block 295 299 33 3 = [
    ⟨99,⟨2,3,⟨33,11,4,1,11,3,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 295 299 36 3 = [
    ⟨99,⟨2,3,⟨36,9,9,2,9,7,4⟩⟩⟩] := by
  decide +kernel

private theorem at39 : block 295 299 39 3 = [] := by
  decide +kernel

private theorem at42 : block 295 299 42 2 = [
    ⟨99,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 295 299 44 2 = [] := by
  decide +kernel

private theorem at46 : block 295 299 46 3 = [] := by
  decide +kernel

private theorem at49 : block 295 299 49 3 = [
    ⟨99,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at52 : block 295 299 52 2 = [] := by
  decide +kernel

private theorem at54 : block 295 299 54 2 = [] := by
  decide +kernel

private theorem at56 : block 295 299 56 2 = [
    ⟨99,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at58 : block 295 299 58 2 = [] := by
  decide +kernel

private theorem at60 : block 295 299 60 1 = [
    ⟨99,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 295 299 61 2 = [] := by
  decide +kernel

private theorem at63 : block 295 299 63 3 = [] := by
  decide +kernel

private theorem at66 : block 295 299 66 2 = [] := by
  decide +kernel

private theorem at68 : block 295 299 68 2 = [] := by
  decide +kernel

private theorem at70 : block 295 299 70 4 = [
    ⟨99,⟨2,3,⟨72,27,3,1,9,2,24⟩⟩⟩] := by
  decide +kernel

private theorem at74 : block 295 299 74 6 = [
    ⟨99,⟨2,3,⟨77,22,4,1,11,3,8⟩⟩⟩] := by
  decide +kernel

private theorem at80 : block 295 299 80 6 = [] := by
  decide +kernel

private theorem at86 : block 295 299 86 11 = [] := by
  decide +kernel

theorem corners299 : cornerCases 295 299 = [
    ⟨99,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨33,11,4,1,11,3,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨36,9,9,2,9,7,4⟩⟩⟩,
    ⟨99,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩,
    ⟨99,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨72,27,3,1,9,2,24⟩⟩⟩,
    ⟨99,⟨2,3,⟨77,22,4,1,11,3,8⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 295 299 0 20 77,
    at0,
    block_add 295 299 20 6 71,
    at20,
    block_add 295 299 26 4 67,
    at26,
    block_add 295 299 30 3 64,
    at30,
    block_add 295 299 33 3 61,
    at33,
    block_add 295 299 36 3 58,
    at36,
    block_add 295 299 39 3 55,
    at39,
    block_add 295 299 42 2 53,
    at42,
    block_add 295 299 44 2 51,
    at44,
    block_add 295 299 46 3 48,
    at46,
    block_add 295 299 49 3 45,
    at49,
    block_add 295 299 52 2 43,
    at52,
    block_add 295 299 54 2 41,
    at54,
    block_add 295 299 56 2 39,
    at56,
    block_add 295 299 58 2 37,
    at58,
    block_add 295 299 60 1 36,
    at60,
    block_add 295 299 61 2 34,
    at61,
    block_add 295 299 63 3 31,
    at63,
    block_add 295 299 66 2 29,
    at66,
    block_add 295 299 68 2 27,
    at68,
    block_add 295 299 70 4 23,
    at70,
    block_add 295 299 74 6 17,
    at74,
    block_add 295 299 80 6 11,
    at80,
    at86]
  rfl

end J2.Sieve

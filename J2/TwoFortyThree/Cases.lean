module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 243 through 244 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false

private theorem at0 : block 243 244 0 18 = [] := by
  decide +kernel

private theorem at18 : block 243 244 18 5 = [] := by
  decide +kernel

private theorem at23 : block 243 244 23 5 = [
    ⟨81,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at28 : block 243 244 28 5 = [] := by
  decide +kernel

private theorem at33 : block 243 244 33 5 = [
    ⟨81,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at38 : block 243 244 38 5 = [
    ⟨81,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at43 : block 243 244 43 5 = [] := by
  decide +kernel

private theorem at48 : block 243 244 48 5 = [
    ⟨81,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at53 : block 243 244 53 5 = [] := by
  decide +kernel

private theorem at58 : block 243 244 58 5 = [
    ⟨81,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at63 : block 243 244 63 5 = [] := by
  decide +kernel

private theorem at68 : block 243 244 68 5 = [] := by
  decide +kernel

private theorem at73 : block 243 244 73 6 = [] := by
  decide +kernel

theorem corners244 : cornerCases 243 244 = [
    ⟨81,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨81,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨81,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨81,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨81,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 243 244 0 18 61,
    at0,
    block_add 243 244 18 5 56,
    at18,
    block_add 243 244 23 5 51,
    at23,
    block_add 243 244 28 5 46,
    at28,
    block_add 243 244 33 5 41,
    at33,
    block_add 243 244 38 5 36,
    at38,
    block_add 243 244 43 5 31,
    at43,
    block_add 243 244 48 5 26,
    at48,
    block_add 243 244 53 5 21,
    at53,
    block_add 243 244 58 5 16,
    at58,
    block_add 243 244 63 5 11,
    at63,
    block_add 243 244 68 5 6,
    at68,
    at73]
  rfl

end J2.Sieve

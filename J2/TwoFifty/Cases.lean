module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 250 through 251 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false

private theorem at0 : block 250 251 0 18 = [] := by
  decide +kernel

private theorem at18 : block 250 251 18 5 = [] := by
  decide +kernel

private theorem at23 : block 250 251 23 5 = [] := by
  decide +kernel

private theorem at28 : block 250 251 28 5 = [] := by
  decide +kernel

private theorem at33 : block 250 251 33 5 = [
    ⟨50,⟨2,5,⟨35,15,5,2,5,3,3⟩⟩⟩,
    ⟨50,⟨4,5,⟨35,15,5,2,5,3,4⟩⟩⟩] := by
  decide +kernel

private theorem at38 : block 250 251 38 5 = [
    ⟨50,⟨2,5,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨4,5,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨2,5,⟨40,10,5,1,10,4,8⟩⟩⟩,
    ⟨50,⟨4,5,⟨40,10,5,1,10,4,8⟩⟩⟩] := by
  decide +kernel

private theorem at43 : block 250 251 43 5 = [] := by
  decide +kernel

private theorem at48 : block 250 251 48 5 = [] := by
  decide +kernel

private theorem at53 : block 250 251 53 5 = [] := by
  decide +kernel

private theorem at58 : block 250 251 58 5 = [] := by
  decide +kernel

private theorem at63 : block 250 251 63 5 = [] := by
  decide +kernel

private theorem at68 : block 250 251 68 5 = [] := by
  decide +kernel

private theorem at73 : block 250 251 73 5 = [] := by
  decide +kernel

private theorem at78 : block 250 251 78 3 = [] := by
  decide +kernel

theorem corners251 : cornerCases 250 251 = [
    ⟨50,⟨2,5,⟨35,15,5,2,5,3,3⟩⟩⟩,
    ⟨50,⟨4,5,⟨35,15,5,2,5,3,4⟩⟩⟩,
    ⟨50,⟨2,5,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨4,5,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨2,5,⟨40,10,5,1,10,4,8⟩⟩⟩,
    ⟨50,⟨4,5,⟨40,10,5,1,10,4,8⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 250 251 0 18 63,
    at0,
    block_add 250 251 18 5 58,
    at18,
    block_add 250 251 23 5 53,
    at23,
    block_add 250 251 28 5 48,
    at28,
    block_add 250 251 33 5 43,
    at33,
    block_add 250 251 38 5 38,
    at38,
    block_add 250 251 43 5 33,
    at43,
    block_add 250 251 48 5 28,
    at48,
    block_add 250 251 53 5 23,
    at53,
    block_add 250 251 58 5 18,
    at58,
    block_add 250 251 63 5 13,
    at63,
    block_add 250 251 68 5 8,
    at68,
    block_add 250 251 73 5 3,
    at73,
    at78]
  rfl

end J2.Sieve

module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 245 through 249 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false

private theorem at0 : block 245 249 0 18 = [] := by
  decide +kernel

private theorem at18 : block 245 249 18 5 = [] := by
  decide +kernel

private theorem at23 : block 245 249 23 5 = [] := by
  decide +kernel

private theorem at28 : block 245 249 28 5 = [] := by
  decide +kernel

private theorem at33 : block 245 249 33 5 = [] := by
  decide +kernel

private theorem at38 : block 245 249 38 5 = [
    ⟨49,⟨3,5,⟨42,7,7,1,7,6,2⟩⟩⟩] := by
  decide +kernel

private theorem at43 : block 245 249 43 5 = [] := by
  decide +kernel

private theorem at48 : block 245 249 48 5 = [] := by
  decide +kernel

private theorem at53 : block 245 249 53 5 = [] := by
  decide +kernel

private theorem at58 : block 245 249 58 5 = [] := by
  decide +kernel

private theorem at63 : block 245 249 63 5 = [] := by
  decide +kernel

private theorem at68 : block 245 249 68 5 = [] := by
  decide +kernel

private theorem at73 : block 245 249 73 5 = [] := by
  decide +kernel

private theorem at78 : block 245 249 78 3 = [] := by
  decide +kernel

theorem corners249 : cornerCases 245 249 = [
    ⟨49,⟨3,5,⟨42,7,7,1,7,6,2⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 245 249 0 18 63,
    at0,
    block_add 245 249 18 5 58,
    at18,
    block_add 245 249 23 5 53,
    at23,
    block_add 245 249 28 5 48,
    at28,
    block_add 245 249 33 5 43,
    at33,
    block_add 245 249 38 5 38,
    at38,
    block_add 245 249 43 5 33,
    at43,
    block_add 245 249 48 5 28,
    at48,
    block_add 245 249 53 5 23,
    at53,
    block_add 245 249 58 5 18,
    at58,
    block_add 245 249 63 5 13,
    at63,
    block_add 245 249 68 5 8,
    at68,
    block_add 245 249 73 5 3,
    at73,
    at78]
  rfl

end J2.Sieve

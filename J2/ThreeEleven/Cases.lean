module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 301 through 311 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false

private theorem at0 : block 301 311 0 20 = [
    ⟨76,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨44,⟨5,7,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨16,⟨13,19,⟨12,4,4,1,4,3,3⟩⟩⟩] := by
  decide +kernel

private theorem at20 : block 301 311 20 6 = [
    ⟨28,⟨6,11,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨28,⟨4,11,⟨21,7,7,2,7,5,3⟩⟩⟩,
    ⟨102,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 301 311 26 4 = [
    ⟨76,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩] := by
  decide +kernel

private theorem at30 : block 301 311 30 3 = [] := by
  decide +kernel

private theorem at33 : block 301 311 33 3 = [
    ⟨102,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 301 311 36 3 = [] := by
  decide +kernel

private theorem at39 : block 301 311 39 3 = [] := by
  decide +kernel

private theorem at42 : block 301 311 42 2 = [
    ⟨102,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 301 311 44 2 = [
    ⟨76,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 301 311 46 3 = [] := by
  decide +kernel

private theorem at49 : block 301 311 49 3 = [
    ⟨102,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at52 : block 301 311 52 2 = [] := by
  decide +kernel

private theorem at54 : block 301 311 54 2 = [] := by
  decide +kernel

private theorem at56 : block 301 311 56 2 = [
    ⟨76,⟨3,4,⟨57,19,7,2,19,5,7⟩⟩⟩,
    ⟨76,⟨3,4,⟨57,19,19,6,19,13,3⟩⟩⟩,
    ⟨102,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at58 : block 301 311 58 2 = [] := by
  decide +kernel

private theorem at60 : block 301 311 60 1 = [
    ⟨76,⟨3,4,⟨60,16,4,1,4,3,3⟩⟩⟩,
    ⟨102,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 301 311 61 2 = [] := by
  decide +kernel

private theorem at63 : block 301 311 63 3 = [] := by
  decide +kernel

private theorem at66 : block 301 311 66 2 = [
    ⟨102,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at68 : block 301 311 68 2 = [] := by
  decide +kernel

private theorem at70 : block 301 311 70 4 = [] := by
  decide +kernel

private theorem at74 : block 301 311 74 6 = [
    ⟨102,⟨2,3,⟨75,27,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at80 : block 301 311 80 6 = [
    ⟨102,⟨2,3,⟨85,17,6,1,17,5,5⟩⟩⟩,
    ⟨102,⟨2,3,⟨85,17,17,3,34,14,5⟩⟩⟩] := by
  decide +kernel

private theorem at86 : block 301 311 86 6 = [] := by
  decide +kernel

private theorem at92 : block 301 311 92 9 = [] := by
  decide +kernel

theorem corners311 : cornerCases 301 311 = [
    ⟨76,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨44,⟨5,7,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨16,⟨13,19,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨28,⟨6,11,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨28,⟨4,11,⟨21,7,7,2,7,5,3⟩⟩⟩,
    ⟨102,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨76,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨102,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨102,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨76,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩,
    ⟨102,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨76,⟨3,4,⟨57,19,7,2,19,5,7⟩⟩⟩,
    ⟨76,⟨3,4,⟨57,19,19,6,19,13,3⟩⟩⟩,
    ⟨102,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩,
    ⟨76,⟨3,4,⟨60,16,4,1,4,3,3⟩⟩⟩,
    ⟨102,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨102,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩,
    ⟨102,⟨2,3,⟨75,27,3,1,6,2,17⟩⟩⟩,
    ⟨102,⟨2,3,⟨85,17,6,1,17,5,5⟩⟩⟩,
    ⟨102,⟨2,3,⟨85,17,17,3,34,14,5⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 301 311 0 20 81,
    at0,
    block_add 301 311 20 6 75,
    at20,
    block_add 301 311 26 4 71,
    at26,
    block_add 301 311 30 3 68,
    at30,
    block_add 301 311 33 3 65,
    at33,
    block_add 301 311 36 3 62,
    at36,
    block_add 301 311 39 3 59,
    at39,
    block_add 301 311 42 2 57,
    at42,
    block_add 301 311 44 2 55,
    at44,
    block_add 301 311 46 3 52,
    at46,
    block_add 301 311 49 3 49,
    at49,
    block_add 301 311 52 2 47,
    at52,
    block_add 301 311 54 2 45,
    at54,
    block_add 301 311 56 2 43,
    at56,
    block_add 301 311 58 2 41,
    at58,
    block_add 301 311 60 1 40,
    at60,
    block_add 301 311 61 2 38,
    at61,
    block_add 301 311 63 3 35,
    at63,
    block_add 301 311 66 2 33,
    at66,
    block_add 301 311 68 2 31,
    at68,
    block_add 301 311 70 4 27,
    at70,
    block_add 301 311 74 6 21,
    at74,
    block_add 301 311 80 6 15,
    at80,
    block_add 301 311 86 6 9,
    at86,
    at92]
  rfl

end J2.Sieve

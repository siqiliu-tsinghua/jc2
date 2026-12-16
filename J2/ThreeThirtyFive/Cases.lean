module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 330 through 335 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false

private theorem at0 : block 330 335 0 20 = [
    ⟨30,⟨3,11,⟨15,6,3,1,3,2,4⟩⟩⟩] := by
  decide +kernel

private theorem at20 : block 330 335 20 6 = [
    ⟨110,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨110,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨66,⟨3,5,⟨24,9,3,1,3,2,7⟩⟩⟩,
    ⟨111,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 330 335 26 4 = [] := by
  decide +kernel

private theorem at30 : block 330 335 30 3 = [
    ⟨66,⟨3,5,⟨30,12,3,1,6,2,10⟩⟩⟩] := by
  decide +kernel

private theorem at33 : block 330 335 33 3 = [
    ⟨110,⟨2,3,⟨33,11,4,1,11,3,8⟩⟩⟩,
    ⟨66,⟨3,5,⟨33,12,3,1,3,2,7⟩⟩⟩,
    ⟨111,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 330 335 36 3 = [] := by
  decide +kernel

private theorem at39 : block 330 335 39 3 = [
    ⟨110,⟨2,3,⟨40,10,5,1,10,4,6⟩⟩⟩] := by
  decide +kernel

private theorem at42 : block 330 335 42 2 = [
    ⟨111,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 330 335 44 2 = [
    ⟨110,⟨2,3,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨110,⟨2,3,⟨45,10,5,1,5,4,3⟩⟩⟩,
    ⟨110,⟨2,3,⟨45,15,4,1,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 330 335 46 3 = [
    ⟨66,⟨3,5,⟨48,18,3,1,6,2,10⟩⟩⟩,
    ⟨66,⟨2,5,⟨48,18,3,1,6,2,14⟩⟩⟩] := by
  decide +kernel

private theorem at49 : block 330 335 49 3 = [
    ⟨111,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at52 : block 330 335 52 2 = [] := by
  decide +kernel

private theorem at54 : block 330 335 54 2 = [
    ⟨66,⟨2,5,⟨55,11,11,2,11,9,3⟩⟩⟩,
    ⟨66,⟨2,5,⟨55,11,11,2,11,9,5⟩⟩⟩,
    ⟨110,⟨2,3,⟨55,25,5,2,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at56 : block 330 335 56 2 = [
    ⟨111,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at58 : block 330 335 58 2 = [] := by
  decide +kernel

private theorem at60 : block 330 335 60 1 = [
    ⟨111,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨110,⟨2,3,⟨60,25,5,2,5,3,9⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 330 335 61 2 = [] := by
  decide +kernel

private theorem at63 : block 330 335 63 3 = [
    ⟨110,⟨2,3,⟨65,20,4,1,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at66 : block 330 335 66 2 = [
    ⟨111,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at68 : block 330 335 68 2 = [
    ⟨111,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at70 : block 330 335 70 4 = [] := by
  decide +kernel

private theorem at74 : block 330 335 74 6 = [
    ⟨110,⟨2,3,⟨77,22,4,1,11,3,8⟩⟩⟩] := by
  decide +kernel

private theorem at80 : block 330 335 80 6 = [
    ⟨110,⟨2,3,⟨85,25,4,1,15,3,11⟩⟩⟩] := by
  decide +kernel

private theorem at86 : block 330 335 86 6 = [
    ⟨110,⟨2,3,⟨90,20,5,1,10,4,6⟩⟩⟩,
    ⟨110,⟨2,3,⟨90,20,5,1,10,4,14⟩⟩⟩] := by
  decide +kernel

private theorem at92 : block 330 335 92 17 = [] := by
  decide +kernel

theorem corners335 : cornerCases 330 335 = [
    ⟨30,⟨3,11,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨110,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨110,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨66,⟨3,5,⟨24,9,3,1,3,2,7⟩⟩⟩,
    ⟨111,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨66,⟨3,5,⟨30,12,3,1,6,2,10⟩⟩⟩,
    ⟨110,⟨2,3,⟨33,11,4,1,11,3,8⟩⟩⟩,
    ⟨66,⟨3,5,⟨33,12,3,1,3,2,7⟩⟩⟩,
    ⟨111,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨110,⟨2,3,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨111,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨110,⟨2,3,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨110,⟨2,3,⟨45,10,5,1,5,4,3⟩⟩⟩,
    ⟨110,⟨2,3,⟨45,15,4,1,15,3,11⟩⟩⟩,
    ⟨66,⟨3,5,⟨48,18,3,1,6,2,10⟩⟩⟩,
    ⟨66,⟨2,5,⟨48,18,3,1,6,2,14⟩⟩⟩,
    ⟨111,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨66,⟨2,5,⟨55,11,11,2,11,9,3⟩⟩⟩,
    ⟨66,⟨2,5,⟨55,11,11,2,11,9,5⟩⟩⟩,
    ⟨110,⟨2,3,⟨55,25,5,2,15,3,11⟩⟩⟩,
    ⟨111,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩,
    ⟨111,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨110,⟨2,3,⟨60,25,5,2,5,3,9⟩⟩⟩,
    ⟨110,⟨2,3,⟨65,20,4,1,15,3,11⟩⟩⟩,
    ⟨111,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩,
    ⟨111,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩,
    ⟨110,⟨2,3,⟨77,22,4,1,11,3,8⟩⟩⟩,
    ⟨110,⟨2,3,⟨85,25,4,1,15,3,11⟩⟩⟩,
    ⟨110,⟨2,3,⟨90,20,5,1,10,4,6⟩⟩⟩,
    ⟨110,⟨2,3,⟨90,20,5,1,10,4,14⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 330 335 0 20 89,
    at0,
    block_add 330 335 20 6 83,
    at20,
    block_add 330 335 26 4 79,
    at26,
    block_add 330 335 30 3 76,
    at30,
    block_add 330 335 33 3 73,
    at33,
    block_add 330 335 36 3 70,
    at36,
    block_add 330 335 39 3 67,
    at39,
    block_add 330 335 42 2 65,
    at42,
    block_add 330 335 44 2 63,
    at44,
    block_add 330 335 46 3 60,
    at46,
    block_add 330 335 49 3 57,
    at49,
    block_add 330 335 52 2 55,
    at52,
    block_add 330 335 54 2 53,
    at54,
    block_add 330 335 56 2 51,
    at56,
    block_add 330 335 58 2 49,
    at58,
    block_add 330 335 60 1 48,
    at60,
    block_add 330 335 61 2 46,
    at61,
    block_add 330 335 63 3 43,
    at63,
    block_add 330 335 66 2 41,
    at66,
    block_add 330 335 68 2 39,
    at68,
    block_add 330 335 70 4 35,
    at70,
    block_add 330 335 74 6 29,
    at74,
    block_add 330 335 80 6 23,
    at80,
    block_add 330 335 86 6 17,
    at86,
    at92]
  rfl

end J2.Sieve

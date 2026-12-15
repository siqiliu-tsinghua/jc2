module

public import J2.Sieve.Blocks

/-! # Surviving corners for degrees 288 through 293 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false

private theorem at0 : block 288 293 0 20 = [
    ⟨72,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨24,⟨5,12,⟨15,6,3,1,3,2,5⟩⟩⟩] := by
  decide +kernel

private theorem at20 : block 288 293 20 6 = [
    ⟨72,⟨3,4,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨96,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at26 : block 288 293 26 4 = [
    ⟨72,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨96,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at30 : block 288 293 30 3 = [] := by
  decide +kernel

private theorem at33 : block 288 293 33 3 = [
    ⟨96,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at36 : block 288 293 36 3 = [
    ⟨96,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩] := by
  decide +kernel

private theorem at39 : block 288 293 39 3 = [
    ⟨96,⟨2,3,⟨40,16,8,3,8,5,3⟩⟩⟩] := by
  decide +kernel

private theorem at42 : block 288 293 42 2 = [
    ⟨96,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at44 : block 288 293 44 2 = [
    ⟨72,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩,
    ⟨96,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at46 : block 288 293 46 3 = [] := by
  decide +kernel

private theorem at49 : block 288 293 49 3 = [
    ⟨96,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨3,4,⟨51,18,3,1,3,2,11⟩⟩⟩] := by
  decide +kernel

private theorem at52 : block 288 293 52 2 = [] := by
  decide +kernel

private theorem at54 : block 288 293 54 2 = [] := by
  decide +kernel

private theorem at56 : block 288 293 56 2 = [
    ⟨72,⟨3,4,⟨56,16,4,1,8,3,6⟩⟩⟩,
    ⟨96,⟨2,3,⟨56,16,4,1,8,3,8⟩⟩⟩,
    ⟨72,⟨3,4,⟨56,16,4,1,8,3,12⟩⟩⟩,
    ⟨72,⟨3,4,⟨56,16,4,1,8,3,14⟩⟩⟩,
    ⟨96,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at58 : block 288 293 58 2 = [] := by
  decide +kernel

private theorem at60 : block 288 293 60 1 = [
    ⟨72,⟨3,4,⟨60,12,6,1,12,5,6⟩⟩⟩,
    ⟨72,⟨3,4,⟨60,12,6,1,12,5,8⟩⟩⟩,
    ⟨96,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩,
    ⟨96,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨96,⟨2,3,⟨60,24,3,1,12,2,20⟩⟩⟩] := by
  decide +kernel

private theorem at61 : block 288 293 61 2 = [] := by
  decide +kernel

private theorem at63 : block 288 293 63 3 = [] := by
  decide +kernel

private theorem at66 : block 288 293 66 2 = [
    ⟨96,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩] := by
  decide +kernel

private theorem at68 : block 288 293 68 2 = [
    ⟨96,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩] := by
  decide +kernel

private theorem at70 : block 288 293 70 10 = [
    ⟨96,⟨2,3,⟨72,24,4,1,24,3,18⟩⟩⟩,
    ⟨96,⟨2,3,⟨76,20,4,1,4,3,7⟩⟩⟩] := by
  decide +kernel

private theorem at80 : block 288 293 80 15 = [] := by
  decide +kernel

theorem corners293 : cornerCases 288 293 = [
    ⟨72,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨24,⟨5,12,⟨15,6,3,1,3,2,5⟩⟩⟩,
    ⟨72,⟨3,4,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨96,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨96,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨96,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩,
    ⟨96,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨96,⟨2,3,⟨40,16,8,3,8,5,3⟩⟩⟩,
    ⟨96,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩,
    ⟨72,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩,
    ⟨96,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩,
    ⟨96,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨3,4,⟨51,18,3,1,3,2,11⟩⟩⟩,
    ⟨72,⟨3,4,⟨56,16,4,1,8,3,6⟩⟩⟩,
    ⟨96,⟨2,3,⟨56,16,4,1,8,3,8⟩⟩⟩,
    ⟨72,⟨3,4,⟨56,16,4,1,8,3,12⟩⟩⟩,
    ⟨72,⟨3,4,⟨56,16,4,1,8,3,14⟩⟩⟩,
    ⟨96,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩,
    ⟨72,⟨3,4,⟨60,12,6,1,12,5,6⟩⟩⟩,
    ⟨72,⟨3,4,⟨60,12,6,1,12,5,8⟩⟩⟩,
    ⟨96,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩,
    ⟨96,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨96,⟨2,3,⟨60,24,3,1,12,2,20⟩⟩⟩,
    ⟨96,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩,
    ⟨96,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩,
    ⟨96,⟨2,3,⟨72,24,4,1,24,3,18⟩⟩⟩,
    ⟨96,⟨2,3,⟨76,20,4,1,4,3,7⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 288 293 0 20 75,
    at0,
    block_add 288 293 20 6 69,
    at20,
    block_add 288 293 26 4 65,
    at26,
    block_add 288 293 30 3 62,
    at30,
    block_add 288 293 33 3 59,
    at33,
    block_add 288 293 36 3 56,
    at36,
    block_add 288 293 39 3 53,
    at39,
    block_add 288 293 42 2 51,
    at42,
    block_add 288 293 44 2 49,
    at44,
    block_add 288 293 46 3 46,
    at46,
    block_add 288 293 49 3 43,
    at49,
    block_add 288 293 52 2 41,
    at52,
    block_add 288 293 54 2 39,
    at54,
    block_add 288 293 56 2 37,
    at56,
    block_add 288 293 58 2 35,
    at58,
    block_add 288 293 60 1 34,
    at60,
    block_add 288 293 61 2 32,
    at61,
    block_add 288 293 63 3 29,
    at63,
    block_add 288 293 66 2 27,
    at66,
    block_add 288 293 68 2 25,
    at68,
    block_add 288 293 70 10 15,
    at70,
    at80]
  rfl

end J2.Sieve

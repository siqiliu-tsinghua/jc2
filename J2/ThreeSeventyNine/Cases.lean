module

public import J2.Sieve.Blocks
import J2.Sieve.CornerOrder

/-! # Surviving corners for degrees 378 through 379 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem at0 : block 378 379 0 20 = [
    ⟨54,⟨2,7,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨54,⟨3,7,⟨15,6,3,1,3,2,5⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at20 : block 378 379 20 6 = [
    ⟨126,⟨2,3,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨54,⟨2,7,⟨24,9,3,1,3,2,4⟩⟩⟩,
    ⟨54,⟨3,7,⟨24,9,3,1,3,2,5⟩⟩⟩,
    ⟨126,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at26 : block 378 379 26 4 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at30 : block 378 379 30 3 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at33 : block 378 379 33 3 = [
    ⟨126,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨126,⟨2,3,⟨35,7,7,1,14,6,5⟩⟩⟩,
    ⟨42,⟨4,9,⟨35,7,7,1,14,6,5⟩⟩⟩,
    ⟨126,⟨2,3,⟨35,21,7,4,7,3,5⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at36 : block 378 379 36 3 = [
    ⟨126,⟨2,3,⟨36,9,9,2,9,7,4⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at39 : block 378 379 39 3 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at42 : block 378 379 42 2 = [
    ⟨126,⟨2,3,⟨42,7,7,1,7,6,6⟩⟩⟩,
    ⟨126,⟨2,3,⟨42,14,7,2,14,5,6⟩⟩⟩,
    ⟨126,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at44 : block 378 379 44 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at46 : block 378 379 46 3 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at49 : block 378 379 49 3 = [
    ⟨126,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at52 : block 378 379 52 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at54 : block 378 379 54 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at56 : block 378 379 56 2 = [
    ⟨126,⟨2,3,⟨56,14,5,1,14,4,9⟩⟩⟩,
    ⟨126,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at58 : block 378 379 58 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at60 : block 378 379 60 1 = [
    ⟨126,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨126,⟨2,3,⟨60,24,3,1,12,2,20⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at61 : block 378 379 61 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at63 : block 378 379 63 2 = [
    ⟨126,⟨2,3,⟨63,27,3,1,18,2,21⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at65 : block 378 379 65 2 = [
    ⟨126,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at67 : block 378 379 67 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at69 : block 378 379 69 2 = [
    ⟨126,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩,
    ⟨126,⟨2,3,⟨70,21,7,2,7,5,2⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at71 : block 378 379 71 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at73 : block 378 379 73 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at75 : block 378 379 75 3 = [
    ⟨126,⟨2,3,⟨75,27,3,1,6,2,17⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at78 : block 378 379 78 1 = [
    ⟨126,⟨2,3,⟨78,27,3,1,3,2,8⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at79 : block 378 379 79 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at81 : block 378 379 81 1 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at82 : block 378 379 82 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at84 : block 378 379 84 1 = [
    ⟨126,⟨2,3,⟨84,14,7,1,14,6,5⟩⟩⟩,
    ⟨126,⟨2,3,⟨84,30,3,1,6,2,17⟩⟩⟩,
    ⟨126,⟨2,3,⟨84,30,3,1,6,2,24⟩⟩⟩,
    ⟨126,⟨2,3,⟨84,30,3,1,6,2,26⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at85 : block 378 379 85 2 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at87 : block 378 379 87 3 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at90 : block 378 379 90 1 = [
    ⟨126,⟨2,3,⟨90,36,3,1,18,2,21⟩⟩⟩,
    ⟨126,⟨2,3,⟨90,36,3,1,18,2,24⟩⟩⟩,
    ⟨126,⟨2,3,⟨90,36,3,1,18,2,30⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at91 : block 378 379 91 3 = [
    ⟨126,⟨2,3,⟨91,14,7,1,7,6,6⟩⟩⟩,
    ⟨126,⟨2,3,⟨91,21,5,1,14,4,9⟩⟩⟩,
    ⟨126,⟨2,3,⟨93,33,3,1,6,2,17⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at94 : block 378 379 94 4 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at98 : block 378 379 98 5 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at103 : block 378 379 103 6 = [
    ⟨126,⟨2,3,⟨105,21,7,1,42,6,12⟩⟩⟩,
    ⟨126,⟨2,3,⟨105,21,7,1,42,6,15⟩⟩⟩,
    ⟨126,⟨2,3,⟨105,21,21,4,21,17,5⟩⟩⟩] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at109 : block 378 379 109 8 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

private theorem at117 : block 378 379 117 7 = [] := by
  rw [CornerOrder.block_eq]
  decide +kernel

theorem corners379 : cornerCases 378 379 = [
    ⟨54,⟨2,7,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨54,⟨3,7,⟨15,6,3,1,3,2,5⟩⟩⟩,
    ⟨126,⟨2,3,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨54,⟨2,7,⟨24,9,3,1,3,2,4⟩⟩⟩,
    ⟨54,⟨3,7,⟨24,9,3,1,3,2,5⟩⟩⟩,
    ⟨126,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨126,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨126,⟨2,3,⟨35,7,7,1,14,6,5⟩⟩⟩,
    ⟨42,⟨4,9,⟨35,7,7,1,14,6,5⟩⟩⟩,
    ⟨126,⟨2,3,⟨35,21,7,4,7,3,5⟩⟩⟩,
    ⟨126,⟨2,3,⟨36,9,9,2,9,7,4⟩⟩⟩,
    ⟨126,⟨2,3,⟨42,7,7,1,7,6,6⟩⟩⟩,
    ⟨126,⟨2,3,⟨42,14,7,2,14,5,6⟩⟩⟩,
    ⟨126,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨126,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨126,⟨2,3,⟨56,14,5,1,14,4,9⟩⟩⟩,
    ⟨126,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩,
    ⟨126,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨126,⟨2,3,⟨60,24,3,1,12,2,20⟩⟩⟩,
    ⟨126,⟨2,3,⟨63,27,3,1,18,2,21⟩⟩⟩,
    ⟨126,⟨2,3,⟨66,24,3,1,6,2,17⟩⟩⟩,
    ⟨126,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩,
    ⟨126,⟨2,3,⟨70,21,7,2,7,5,2⟩⟩⟩,
    ⟨126,⟨2,3,⟨75,27,3,1,6,2,17⟩⟩⟩,
    ⟨126,⟨2,3,⟨78,27,3,1,3,2,8⟩⟩⟩,
    ⟨126,⟨2,3,⟨84,14,7,1,14,6,5⟩⟩⟩,
    ⟨126,⟨2,3,⟨84,30,3,1,6,2,17⟩⟩⟩,
    ⟨126,⟨2,3,⟨84,30,3,1,6,2,24⟩⟩⟩,
    ⟨126,⟨2,3,⟨84,30,3,1,6,2,26⟩⟩⟩,
    ⟨126,⟨2,3,⟨90,36,3,1,18,2,21⟩⟩⟩,
    ⟨126,⟨2,3,⟨90,36,3,1,18,2,24⟩⟩⟩,
    ⟨126,⟨2,3,⟨90,36,3,1,18,2,30⟩⟩⟩,
    ⟨126,⟨2,3,⟨91,14,7,1,7,6,6⟩⟩⟩,
    ⟨126,⟨2,3,⟨91,21,5,1,14,4,9⟩⟩⟩,
    ⟨126,⟨2,3,⟨93,33,3,1,6,2,17⟩⟩⟩,
    ⟨126,⟨2,3,⟨105,21,7,1,42,6,12⟩⟩⟩,
    ⟨126,⟨2,3,⟨105,21,7,1,42,6,15⟩⟩⟩,
    ⟨126,⟨2,3,⟨105,21,21,4,21,17,5⟩⟩⟩] := by
  rw [corner_blocks,
    block_add 378 379 0 20 104,
    at0,
    block_add 378 379 20 6 98,
    at20,
    block_add 378 379 26 4 94,
    at26,
    block_add 378 379 30 3 91,
    at30,
    block_add 378 379 33 3 88,
    at33,
    block_add 378 379 36 3 85,
    at36,
    block_add 378 379 39 3 82,
    at39,
    block_add 378 379 42 2 80,
    at42,
    block_add 378 379 44 2 78,
    at44,
    block_add 378 379 46 3 75,
    at46,
    block_add 378 379 49 3 72,
    at49,
    block_add 378 379 52 2 70,
    at52,
    block_add 378 379 54 2 68,
    at54,
    block_add 378 379 56 2 66,
    at56,
    block_add 378 379 58 2 64,
    at58,
    block_add 378 379 60 1 63,
    at60,
    block_add 378 379 61 2 61,
    at61,
    block_add 378 379 63 2 59,
    at63,
    block_add 378 379 65 2 57,
    at65,
    block_add 378 379 67 2 55,
    at67,
    block_add 378 379 69 2 53,
    at69,
    block_add 378 379 71 2 51,
    at71,
    block_add 378 379 73 2 49,
    at73,
    block_add 378 379 75 3 46,
    at75,
    block_add 378 379 78 1 45,
    at78,
    block_add 378 379 79 2 43,
    at79,
    block_add 378 379 81 1 42,
    at81,
    block_add 378 379 82 2 40,
    at82,
    block_add 378 379 84 1 39,
    at84,
    block_add 378 379 85 2 37,
    at85,
    block_add 378 379 87 3 34,
    at87,
    block_add 378 379 90 1 33,
    at90,
    block_add 378 379 91 3 30,
    at91,
    block_add 378 379 94 4 26,
    at94,
    block_add 378 379 98 5 21,
    at98,
    block_add 378 379 103 6 15,
    at103,
    block_add 378 379 109 8 7,
    at109,
    at117]
  rfl

end J2.Sieve

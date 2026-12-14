module

public import J2.Ninefold.Linear
public import J2.Check.LinearMod

/-! # A left inverse for the twenty gaps and one independent first variation -/

@[expose] public section
noncomputable section
namespace J2.Ninefold

open Check.LinearMod

def block (q : ℕ) (a : ℕ → ℤ) (i j : ℕ) : ℤ :=
  if j = 0 then conv a kFive i/11 else if j < i then q*a (i-(j+1)) else 0

def last : ℕ → ℤ
  | 0 => -3000
  | 4 => 270
  | 5 => -10470
  | 6 => 3300
  | 7 => -22100
  | 8 => 5600
  | _ => 0

def matrix (i : ℕ) : ℕ → ℤ :=
  if i < 12 then block 2 kFive (i+10) else if i < 20 then block 3 square (i+2) else last

-- Each hexadecimal digit is one residue with the first column on the right.
-- Both tables can be regenerated with tools/certificates/ninefold.py.
def direct : ℕ → ℕ
  | 0 => 0x000000000002a45799266
  | 1 => 0x00000000002a457992602
  | 2 => 0x0000000002a4579926003
  | 3 => 0x000000002a45799260092
  | 4 => 0x00000002a45799260091a
  | 5 => 0x0000002a4579926009174
  | 6 => 0x000002a45799260091768
  | 7 => 0x00002a457992600917644
  | 8 => 0x0002a4579926009176423
  | 9 => 0x002a45799260091764221
  | 10 => 0x02a457992600917642299
  | 11 => 0x2a457992600917642295a
  | 12 => 0x000000038a99800000003
  | 13 => 0x00000038a998000000005
  | 14 => 0x0000038a9980000000003
  | 15 => 0x000038a99800000000002
  | 16 => 0x00038a998000000000006
  | 17 => 0x0038a9980000000000007
  | 18 => 0x038a9980000000000000a
  | 19 => 0x38a998000000000000007
  | 20 => 0x0000000000001a0260003
  | _ => 0

def inverse : ℕ → ℕ
  | 0 => 0x0a5a30000700000000007
  | 1 => 0x18605a073a88546304795
  | 2 => 0x1a378a077733a86361821
  | 3 => 0x55a566068987128a3774a
  | 4 => 0x687165425a1a409a63617
  | 5 => 0x938246467145702044508
  | 6 => 0x57214a947651143801717
  | 7 => 0x965aa0203281a73504269
  | 8 => 0x0a9312393758570000007
  | 9 => 0x023783930885700000003
  | 10 => 0x01a269300457000000067
  | 11 => 0x057a63000970000000634
  | 12 => 0xa56201048933675802787
  | 13 => 0xa5a821044988135802924
  | 14 => 0x677725053634a9370a875
  | 15 => 0x5a26667967a17084015aa
  | 16 => 0x2a4015754776461607600
  | 17 => 0x6a150127476a5a370a4a6
  | 18 => 0x2a36809087354a1607950
  | 19 => 0x049019828516180000005
  | 20 => 0x040a7828006180000000a
  | _ => 0

set_option maxHeartbeats 4000000 in
theorem table : ∀ i j : Fin 21, (matrix i j-packed direct i j) % 11 = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem multiply : ∀ i j : Fin 21,
    (product 21 (packed inverse) (packed direct) i j-identity i j) % 11 = 0 := by
  decide +kernel

theorem injective {K : Type*} [Field K] [CharP K 11] {v : ℕ → K}
    (hz : ∀ i < 21, action 21 matrix v i = 0) : ∀ i < 21, v i = 0 :=
  Check.LinearMod.injective (p := 11) table multiply hz

end J2.Ninefold

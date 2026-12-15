module

public import J2.DoubleSeven.Determinant
public import J2.Check.Third

/-! # Parameters for the five possible pairs of angular values at each endpoint -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check TwoTwentyEight TwoTwentyEight.Angular

variable {K L : Type*} [CommRing K] [CommRing L]

/-- Two roots and their reciprocals are provided to avoid searching in the
residue field. The square root uses the first mark's variance as unit. -/
structure Seed where
  r : ℕ
  s : ℕ
  m : ℕ
  i : ℕ
  w : ℕ
  w' : ℕ
  d : ℕ
  d' : ℕ

def seed : Fin 5 → Seed
  | 0 => ⟨948,1327,526,2684,70,2298,1,1⟩
  | 1 => ⟨1968,569,44,3366,5090,1520,856,1958⟩
  | 2 => ⟨143,1637,4142,331,1389,3153,1428,3165⟩
  | 3 => ⟨971,2949,999,5097,4080,2405,272,4941⟩
  | 4 => ⟨1164,3898,995,4080,2199,328,854,2315⟩

def ratio (i j : Fin 5) (z : K) := -((seed j).w:K)*(seed i).w'*z
def inverse (i j : Fin 5) (z : K) := -((seed i).w:K)*(seed j).w'*z^2
def scale (i j : Fin 5) (b : Bool) (K : Type*) [CommRing K] :=
  let k := ((seed j).d:K)*(seed i).d'
  if b then -k else k

def sample (i j : Fin 5) (b : Bool) (z : K) : Frame K :=
  ⟨(seed i).r,(seed i).s,(seed j).r,(seed j).s,ratio i j z,ratio i j z*scale i j b K,
    inverse i j z,(seed i).i,(seed j).i⟩

theorem sample_map (i j : Fin 5) (b : Bool) (z : K) (φ : K →+* L) :
    (sample i j b z).map φ = sample i j b (φ z) := by
  cases b <;> simp [Frame.map,sample,ratio,scale,inverse]

abbrev Fp := ZMod 5189

def omega : Third Fp := ⟨0,1⟩

end Extra

end J2.DoubleSeven

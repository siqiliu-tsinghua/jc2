module

public import J2.ThreeEightyNine.TwoMark
public import J2.Residue.FactorValue

/-! # Local coordinates and vanishing thresholds at the exterior points -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

/-- An exterior root in the square-root coordinate. The last two
coefficients are needed only at a nonzero pair of children. -/
structure Arc (K : Type*) [Field K] where
  c : K
  w : K
  tail : Plane K
  smooth : w ≠ 0 → ∃ d e : K, tail = MvPolynomial.C d + MvPolynomial.C e*x K + x K^2*y K

namespace Arc

def view (a : Arc K) (z : K) := subst (x K^2)
  (MvPolynomial.C z + MvPolynomial.C a.c*x K^2 + MvPolynomial.C a.w*x K^3 + x K^4*a.tail)

def side (a : Arc K) (z : K) := subst (x K^2)
  (MvPolynomial.C z + MvPolynomial.C a.c*x K^2 + x K^3*y K)

/-- Bounds for the principal chart, for the unsplit case, and
for the possible children of multiplicity six, respectively. -/
def Clear (a : Arc K) (z : K) (i : ℕ) (G : Plane K) : Prop :=
  x K^(2*i+1-1446) ∣ a.view z G ∧ (a.w = 0 →
    x K^(2*i+1-1445) ∣ a.view z G ∧ x K^(2*i+1-1449) ∣ a.side z G)

def Holds (a : Arc K) (z : K) (P Q : Plane K) : Prop :=
  ∀ {G : Plane K} {i : ℕ} {v : K}, i ≤ 750 → v ≠ 0 →
    Value (center z P) (center z (G*Q)) 24 3000 i v → a.Clear z i G → False

def quiet (c : K) : Arc K := ⟨c,0,y K,by simp⟩

def pair (c w d e : K) : Arc K :=
  ⟨c,w,MvPolynomial.C d + MvPolynomial.C e*x K + x K^2*y K,fun _ => ⟨d,e,rfl⟩⟩

omit [CharZero K] [IsAlgClosed K] in
theorem quiet_view (c z : K) (G : Plane K) :
    (quiet c).view z G = zoom 4 2 (moved2 G z c) := by
  simp only [quiet,view,zoom,moved2,center,shiftY,subst_subst,subst_x,subst_y,subst_C,
    map_add,map_mul,map_pow,map_zero]
  congr 2
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem side_view (a : Arc K) (z : K) (G : Plane K) :
    a.side z G = zoom 3 2 (moved2 G z a.c) := by
  simp only [side,zoom,moved2,center,shiftY,subst_subst,subst_x,subst_y,subst_C,
    map_add,map_mul,map_pow]
  congr 2
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem pair_view (c w d e z : K) (G : Plane K) :
    (pair c w d e).view z G = zoom 3 1 (marks (zoom 3 2 (moved2 G z c)) w d e) := by
  simp only [pair,view,marks,zoom,moved2,center,shiftY,subst_subst,subst_x,subst_y,subst_C,
    map_add,map_mul,map_pow,pow_one]
  congr 2
  ring

theorem of_quiet (hs : Source P Q 54 774 (-3))
    (hb : Bound (inward 2 1) (moved2 P z c) (-48)) : (quiet c).Holds z P Q := by
  intro G i v hi hv h hq
  have hf := (hq.2 rfl).1
  rw [quiet_view] at hf
  have hb' : Bound (inward (↑(4:ℕ)) (↑(2:ℕ))) (moved2 P z c) (-((4:ℤ)*24)) := by
    intro m hm
    have hh := hb m hm
    rw [wt_inward] at hh ⊢
    omega
  have hh := h.shift (by decide) (by decide : 0 < 1) c
  rw [map_mul,map_mul] at hh
  obtain ⟨B,R,hr,he,rfl⟩ := hh
  have ht := hr.factor_weight (a:=4) (b:=2) (by decide) he (by omega) hv
    ((hs.centered z).shear 1 c) (by decide) (by decide) (by decide) (by decide) hb' hf
  omega

end Arc

end J2.ThreeEightyNine.Eights

module

public import J2.FourClusters.Sample

/-! # Local data at a parent of multiplicity four -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)
open MvPolynomial (pderiv)

variable {ζ μ η : Fin 4 → K[X]} {ξ : Fin 4 → K}

/-- The finite local data used after the angular variables have been
eliminated. Higher coefficients of the curve can still be chosen freely. -/
structure Point (P Q : Plane K) (z J : K) (f g : K[X]) : Prop where
  zero : f.eval 0 = z
  ne : g.eval 0 ≠ 0
  read : ∀ {G : Plane K} {i : ℕ} {v : K}, i ≤ 26 →
    Value (center z P) (center z (G*Q)) 12 400 i v →
    v = (X^20*(atCurve f G*g)).coeff i
  jet : ∃ L D : K[X], Amplitude J (g.eval 0) (L.eval 0) (D.eval 0) ∧
    Agree 3 (C (D.eval 0)*(L*g)) (C (L.eval 0*g.eval 0)*D) ∧
    ∀ η, Agree 7 η f → X^48 ∣ atCurve η P ∧
      Agree 44 (atCurve η (pderiv 1 P)) (X^41*L) ∧ Agree 64 (atCurve η Q) (X^61*D)

variable [CharZero K] [IsAlgClosed K]

theorem Input.point (h : Input P Q f J) (hz : f.rootMultiplicity z = 4) :
    ∃ g L, Point P Q z (J/3) g L := by
  obtain ⟨hp,hq,a,b,l,s⟩ := sites h hz
  obtain ⟨g,A,B,p,hv,hc⟩ := s.corner
  obtain ⟨U,R,ht⟩ := prepare9 hc.form.da B
  have ha := hc.amplitude ht (by decide)
  refine ⟨curve z g,down R 8,curve_zero ..,ha.ne,?_,down A 1,down B 0,ha,
    hc.response ht (by decide),?_⟩
  · intro G i v hi hr
    rcases descend hp hq s hv hi hr with ⟨hl,rfl⟩|⟨hl,hh⟩
    · exact (X_pow_dvd_iff.mp (dvd_mul_right _ _) i hl).symm
    rw [weighted hc ht (by omega) hh,← coeff_X_pow_mul _ 20 (i-20),Nat.sub_add_cancel hl]
  intro η hη
  have h₁ : scope (curve z g) P = x K^183*A := by
    rw [← telescope,zoom_eq (a := 1) (b := 1) (m := 12) hp]
    change zoom 15 4 (translateY g (x K^12*focus 1 1 12 (center z P))) = _
    rw [map_mul,map_mul,hv.left,map_pow,show translateY g (x K) = x K from subst_x ..,
      map_pow,show zoom 15 4 (x K) = x K^4 from subst_x ..,← pow_mul,← mul_assoc,← pow_add]
  have h₂ : scope (curve z g) Q = x K^(4*61)*B := by
    rw [← telescope,zoom_eq (a := 1) (b := 1) (m := 16) hq]
    change zoom 15 4 (translateY g (x K^16*focus 1 1 16 (center z Q))) = _
    rw [map_mul,map_mul,hv.right,map_pow,show translateY g (x K) = x K from subst_x ..,
      map_pow,show zoom 15 4 (x K) = x K^4 from subst_x ..,← pow_mul,← mul_assoc,← pow_add]
  exact ⟨sample48 hη h₁ hc.quiet.1,sample41 hη h₁,sample hη h₂⟩

end J2.FourClusters

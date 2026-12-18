module

public import J2.Eight360.Joint

/-! # Joint equality forces an integral return to the inner box -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial
open scoped Classical

open Residue Minors
variable {K : Type*} [Field K] {P Q : Plane K} {a b h : ℕ} {J : K}
variable [CharZero K] [IsAlgClosed K]

theorem Joint.regular (t : Joint P Q)
    (hj : localJac 240 360 P Q = MvPolynomial.C J*x K^598) : RegularAt P 60 4 := by
  suffices ∀ k : ℕ, (∀ a b : ℕ, 0 < a → 0 < b → Wide (front P 60 a b) → b*k < a) →
      RegularAt P 60 4 from this 0 (by simp; intros; assumption)
  intro k hv
  induction hu : 240-k using Nat.strong_induction_on generalizing P Q k with
  | h u ih =>
    have hs : Starts P 60 := t.elim Tight.starts (fun ht => ht.1.starts)
    obtain ⟨a,b,ha,hb,hl,hw,hv'⟩ := slope hs (by decide) (by decide : 0 < 240)
    rcases hl.eq_or_lt with hdl|hlt
    · have hd := weaken (u := 4) (v := 1) hw hb (by omega)
      rw [Nat.cast_one,← Nat.cast_mul] at hd
      exact ⟨0,_,by simpa [zoom] using (zoom_eq (a := 4) (b := 1) hd)⟩
    obtain ⟨hco,hwide⟩ := hv' hlt
    have hs' : Split P P (front P 60 a b) 1 1 60 a b :=
      ⟨hwide.ne,homogeneous_face _ _ _,hwide,hs.front_height ha b,1,1,
        one_ne_zero,one_ne_zero,by simp⟩
    have hdeg := hs'.degree hb
    have hne : col (front P 60 a b) ≠ 0 := fun h => by rw [h,natDegree_zero] at hdeg; omega
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (col (front P 60 a b)) (by
      rw [Polynomial.degree_eq_natDegree hne,hdeg]; simp)
    have hu' := ((order_le_degree _ z).trans_eq hdeg).antisymm
      (Nat.le_of_dvd ((rootMultiplicity_pos hne).mpr hz) (t.divides hj ha hb hlt hw z))
    obtain rfl := hs'.integer hb hco (by decide) hu'
    have hc := hv a 1 ha hb hwide
    let U := subst (x K) (shiftY a z)
    have hj' : localJac 240 360 (U P) (U Q) = MvPolynomial.C J*x K^598 := by
      rw [show U = subst (x K) (shiftY a z) from rfl,localJac_subst_y,hj]
      simp [shiftY,y]
    have hw' : ∀ a' b' : ℕ, 0 < a' → 0 < b' → Wide (front (U P) 60 a' b') → b'*a < a' := by
      intro a' b' h₁ h₂ hw''
      obtain ⟨hb₀,hh₀⟩ := shiftY_front hw z
      exact hw''.after h₁ h₂ hb₀ (hh₀.symm ▸ hs'.translate hu')
    obtain ⟨p,hp⟩ := ih (240-a) (by omega) (t.move ha z) hj' a hw' rfl
    refine ⟨p+C z*X^a,?_⟩
    simpa only [U,subst_subst,subst_x,shiftY,map_add,subst_y,subst_C,map_mul,map_pow,
      along_C,along_X,add_assoc] using hp

end J2.Eight360

module

public import J2.EightLight.Lift
public import J2.EightLight.Phase6
public import J2.EightLight.Phase10
public import J2.EightLight.Phase11
public import J2.EightLight.Reflect
public import J2.Eightfold.Cancellation

/-! # A nonzero third residue for height twenty-four -/

@[expose] public section
noncomputable section
namespace J2.EightLight
open Polynomial Eightfold Eightfold.Mother Residue Poles

variable {K : Type*} [Field K]

theorem no_opposite [CharZero K] [IsAlgClosed K] {M G : Polynomial K}
    (v : Mother.Chart 8 6 M G) (h : Angle.Opposite (M.coeff 8) 1) : False := by
  obtain ⟨A,hA,p,z,u,w,hr,k,hk⟩ := project (read v) h
  apply hk
  have h₆ : ∀ p : Fin 13 → IsLocalRing.ResidueField A, Valid p 6 31 → ∀ i, p i = 0 :=
    fun _ h => Phase6.exclude (read_back (z := 6) (u := 31) h)
  have h₁₀ : ∀ p : Fin 13 → IsLocalRing.ResidueField A, Valid p 10 26 → ∀ i, p i = 0 :=
    fun _ h => Phase10.exclude (read_back (z := 10) (u := 26) h)
  have h₁₁ : ∀ p : Fin 13 → IsLocalRing.ResidueField A, Valid p 11 27 → ∀ i, p i = 0 :=
    fun _ h => Phase11.exclude (read_back (z := 11) (u := 27) h)
  rcases Five.pair hr w.last with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h₆ p w k
  · exact h₁₀ p w k
  · exact h₁₁ p w k
  · exact reflect (p := p) w h₁₀ k
  · exact reflect (p := p) w h₁₁ k
  exact reflect (p := p) w h₆ k

theorem third [CharZero K] [IsAlgClosed K] {P Q T R : Plane K} {J a : K} {f : Polynomial K}
    (h : Face 2 3 3 2 24 P Q f J) (hw : Piece P Q T R (2*24) 30)
    (ht : border T = border P) (hz : f.rootMultiplicity 0 = 1)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ha : f.rootMultiplicity a = 8) : entry R 3 (2*24-1) ≠ 0 := by
  intro he
  obtain ⟨M,G,hg,hc⟩ := chart_of_cancel h hw ht (m := 8) (n := 6) rfl (by decide) rfl
    hz ho ha he
  exact no_opposite hg hc

end J2.EightLight

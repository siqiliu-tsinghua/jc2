module

public import J2.ExtraOctuple.Data

/-! # Eliminating the two eightfold positions in the presence of the extra horizontal root -/

@[expose] public section
noncomputable section
namespace J2.ExtraOctuple
open Polynomial Residue Poles Minors Octuple RationalMinors

variable {K : Type*} [Field K] {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable [CharZero K] [IsAlgClosed K]

/-- In this configuration the two terminal blocks require a pole of order
184 at the origin. Even including the remaining horizontal mass, the
degree at infinity would require a strictly larger pole. -/
theorem Input.pair (t : Input P Q f J) (hne : z ≠ w)
    (hz : f.rootMultiplicity z = 8) (hw : f.rootMultiplicity w = 8)
    (hr : ∀ x, x ≠ z → x ≠ w → f.rootMultiplicity x ≤ 1) : False := by
  have p : Pair (left P) (right Q) 54 z w := by
    refine ⟨by decide,hne,?_,?_,?_,t.face.source⟩
    · rw [t.face.first,order_pow t.face.monic.ne_zero,hz]
    · rw [t.face.first,order_pow t.face.monic.ne_zero,hw]
    intro x h₁ h₂
    rw [t.face.first,order_pow t.face.monic.ne_zero]
    have := hr x h₁ h₂
    omega
  obtain ⟨μ,h₁⟩ := local_block t.face hz hne
  obtain ⟨ν,h₂⟩ := local_block t.face hw hne.symm
  obtain ⟨A,M,ha,ht⟩ := RationalMinors.rows (Q := Q) t.first (by decide) t.top 7
  have hd := mul_ne_zero ha t.top
  obtain ⟨hn,ho⟩ := ht.origin t.first (by decide) t.upper t.upper' t.unit hd
    (h := 8) (n := 30) (l := 32) (by decide) (fun g e => p.full h₁ h₂ g e)
  have hv := ht.budget t.keller t.first (by decide) hd (by decide) hn
    (k := 3) t.degree (by decide) t.infinity (by decide)
    (fun x hx => (t.light hx).trans_lt (by decide)) (n := 184) (by omega)
  rw [t.heavy] at hv
  exact (by decide : ¬ (8*8*156 ≤ 184*54)) hv

end J2.ExtraOctuple

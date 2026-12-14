module

public import J2.Eightfold.Five.Rows
public import J2.Eightfold.Five.Phases

/-! # Preserving a nonzero coefficient of the five-light chart modulo 37 -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother.Five
open Good IsLocalRing

theorem reflect_rows {R K : Type*} [CommRing R] [CommRing K]
    {q a b c d z e f g h i j u : R} (φ : R →+* K) (hi : Function.Injective φ)
    (v : Rows (φ q) (φ a) (φ b) (φ c) (φ d) (φ z) (φ e) (φ f) (φ g) (φ h) (φ i) (φ j) (φ u)) :
    Rows q a b c d z e f g h i j u := by
  constructor <;> apply hi
  · simpa [map_ofNat] using v.eq1
  · simpa [map_ofNat] using v.eq2
  · simpa [map_ofNat] using v.eq3
  · simpa [map_ofNat] using v.eq4
  · simpa [map_ofNat] using v.eq5
  · simpa [map_ofNat] using v.eq6
  · simpa [map_ofNat] using v.eq7
  · simpa [map_ofNat] using v.eq8
  · simpa [map_ofNat] using v.eq9
  · simpa [map_ofNat] using v.eq10
  · simpa [map_ofNat] using v.eq11
  · simpa using v.last

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a b c d z e f g h i j u : K}

/-- The two phase parameters have weight zero and are integral units.
The remaining coordinates are scaled together before applying the residue map. -/
theorem project (v : Rows 1 a b c d z e f g h i j u) (h₀ : Angle.Opposite z 1) :
    ∃ (A : ValuationSubring K) (_ : CharP (ResidueField A) 37)
      (p : Fin 11 → ResidueField A) (z u : ResidueField A),
        Rows (p 0) (p 1) (p 2) (p 3) (p 4) z (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) u ∧
          Angle.Opposite z 1 ∧ ∃ k, p k ≠ 0 := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 37)
  have hz := in_ring A h₀
  have hu : u ∈ A := by
    apply in_ring
    apply Angle.Opposite.scale (z := z) _ (left_ne_zero_of_mul_eq_one v.last)
    rw [v.last,mul_one]
    unfold Angle.Opposite at *
    linear_combination h₀
  let p : Fin 11 → K := ![1,a,b,c,d,e,f,g,h,i,j]
  let w : Fin 11 → ℕ := ![1,1,2,2,1,1,2,3,3,2,1]
  obtain ⟨t,_,ht,k,hk⟩ := Good.weighted A p w (by decide : ∀ i, 0 < w i) ⟨0,one_ne_zero⟩
  let r : Fin 11 → A := fun l => ⟨p l*t^w l,ht l⟩
  have hr : Rows (r 0) (r 1) (r 2) (r 3) (r 4) (⟨z,hz⟩ : A) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10)  ⟨u,hu⟩ := by
    apply reflect_rows A.subtype A.subtype_injective
    change Rows (1*t^1) (a*t^1) (b*t^2) (c*t^2) (d*t^1) z (e*t^1) (f*t^2) (g*t^3) (h*t^3) (i*t^2) (j*t^1) u
    simp only [pow_one]
    exact v.scale t
  refine ⟨A,hA,residue A ∘ r,residue A ⟨z,hz⟩,residue A ⟨u,hu⟩,hr.map (residue A),
    carry h₀ ⟨⟨z,hz⟩,rfl,rfl⟩,k,?_⟩
  rw [Function.comp_apply,show r k = 1 from Subtype.ext hk,map_one]
  exact one_ne_zero

end J2.Eightfold.Mother.Five

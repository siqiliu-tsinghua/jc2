module

public import J2.EightLight.Rows
public import J2.Eightfold.Five.Phases

/-! # Weighted specialization of the two-point clock -/

@[expose] public section
noncomputable section
namespace J2.EightLight
open Good IsLocalRing Eightfold Eightfold.Mother

theorem reflect_rows {R K : Type*} [CommRing R] [CommRing K]
    {q a b c d e f g z h i j k l u : R} (φ : R →+* K) (hi : Function.Injective φ)
    (v : Rows (φ q) (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ g) (φ z) (φ h) (φ i) (φ j) (φ k) (φ l) (φ u)) :
    Rows q a b c d e f g z h i j k l u := by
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
  · simpa [map_ofNat] using v.eq12
  · simpa [map_ofNat] using v.eq13
  · simpa using v.last

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a b c d e f g z h i j k l u : K}

theorem project (v : Rows 1 a b c d e f g z h i j k l u) (h₀ : Angle.Opposite z 1) :
    ∃ (A : ValuationSubring K) (_ : CharP (ResidueField A) 37)
      (p : Fin 13 → ResidueField A) (z u : ResidueField A),
        Rows (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) z (p 8) (p 9) (p 10) (p 11) (p 12) u ∧
          Angle.Opposite z 1 ∧ ∃ i, p i ≠ 0 := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 37)
  have hz := Five.in_ring A h₀
  have hu : u ∈ A := by
    apply Five.in_ring
    apply Angle.Opposite.scale (z := z) _ (left_ne_zero_of_mul_eq_one v.last)
    rw [v.last,mul_one]
    unfold Angle.Opposite at *
    linear_combination h₀
  let p : Fin 13 → K := ![1,a,b,c,d,e,f,g,h,i,j,k,l]
  let w : Fin 13 → ℕ := ![1,1,2,3,4,3,2,1,1,2,3,2,1]
  obtain ⟨t,_,ht,r₀,hr₀⟩ := Good.weighted A p w (by decide : ∀ i, 0 < w i) ⟨0,one_ne_zero⟩
  let r : Fin 13 → A := fun s => ⟨p s*t^w s,ht s⟩
  have hr : Rows (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (⟨z,hz⟩ : A) (r 8) (r 9) (r 10) (r 11) (r 12) ⟨u,hu⟩ := by
    apply reflect_rows A.subtype A.subtype_injective
    change Rows (1*t^1) (a*t^1) (b*t^2) (c*t^3) (d*t^4) (e*t^3) (f*t^2) (g*t^1) z (h*t^1) (i*t^2) (j*t^3) (k*t^2) (l*t^1) u
    simp only [pow_one]
    exact v.scale t
  refine ⟨A,hA,residue A ∘ r,residue A ⟨z,hz⟩,residue A ⟨u,hu⟩,hr.map (residue A),
    Five.carry h₀ ⟨⟨z,hz⟩,rfl,rfl⟩,r₀,?_⟩
  rw [Function.comp_apply,show r r₀ = 1 from Subtype.ext hr₀,map_one]
  exact one_ne_zero

end J2.EightLight

module

public import J2.Fourteen.Integral

/-! # Arbitrary projective scales for the four homogeneous rows -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial IsLocalRing

variable {R S : Type*} [CommRing R] [CommRing S] {f g w U V : R[X]} {a b c d : R} {i j n : ℕ}

variable {x y N u : R}

theorem Band.scale (h : Band w x y N u) (t : R) :
    Band w (x*t) (y*t) (N*t) (u*t) := by
  constructor
  · linear_combination t^2*h.square
  · linear_combination t*h.one
  · linear_combination t*h.zero
  · linear_combination t*h.minus
  · linear_combination t*h.last

theorem Band.of_map (φ : R →+* S) (hi : Function.Injective φ)
    (h : Band (w.map φ) (φ x) (φ y) (φ N) (φ u)) : Band w x y N u := by
  obtain ⟨he,h₁,h₀,hm,hl⟩ := h
  constructor <;> apply hi
  · simpa using he
  · simpa [map_ofNat] using h₁
  · simpa [map_ofNat] using h₀
  · simpa [map_ofNat,response_map] using hm
  · simpa [map_ofNat] using hl

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {w : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n : ℕ}

theorem Test.project [IsAlgClosed K] (h : Test (w.map O.subtype)) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ X Y Z T : O, Band w (a*X) (b*Y) (c*Z) (d*T) ∧ T ≠ 0 ∧
      (red X ≠ 0 ∨ red Y ≠ 0 ∨ red Z ≠ 0 ∨ red T ≠ 0) := by
  obtain ⟨x,y,z,u,hu,he⟩ := h
  let p : Fin 4 → K := ![x,y,z,u]
  let q : Fin 4 → O := ![a,b,c,d]
  have hq (i : Fin 4) : O.subtype (q i) ≠ 0 := by
    rw [Ne,map_eq_zero_iff _ O.subtype_injective]
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  let F (i : Fin 4) := p i / O.subtype (q i)
  have hn : F 3 ≠ 0 := div_ne_zero hu (hq 3)
  obtain ⟨t,ht,hm,j,hj⟩ := Good.weighted O F (fun _ => 1) (fun _ => Nat.one_pos) ⟨3,hn⟩
  simp only [pow_one] at hm hj
  let V (i : Fin 4) : O := ⟨F i*t,hm i⟩
  have hv (i : Fin 4) : O.subtype (q i*V i) = p i*t := by
    rw [map_mul,show O.subtype (V i) = F i*t from rfl,← mul_assoc]
    unfold F
    rw [mul_div_cancel₀ _ (hq i)]
  refine ⟨V 0,V 1,V 2,V 3,Band.of_map O.subtype O.subtype_injective ?_,?_,?_⟩
  · change Band _ (O.subtype (q 0*V 0)) (O.subtype (q 1*V 1))
      (O.subtype (q 2*V 2)) (O.subtype (q 3*V 3))
    simp only [hv]
    exact he.scale t
  · intro hz
    exact mul_ne_zero hn ht ((show O.subtype (V 3) = F 3*t from rfl).symm.trans
      (by rw [hz,map_zero]))
  have hr : red (V j) ≠ 0 := by
    rw [show V j = 1 from Subtype.ext hj,map_one]
    exact one_ne_zero
  fin_cases j <;> tauto

end J2.Fourteen

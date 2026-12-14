module

public import J2.TwoFiftyFive.Triple.LocalizedPhase
public import J2.TwoFiftyFive.Triple.Obstruction

/-! # Mapping centered local factors into the detecting quotient -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {K ι R : Type*} [Field K] [CommRing R] {A : ValuationSubring K}
    {s t : Finset ι} {x y : ι → A} {m : ι → ℕ} {a b d u η : A}

theorem part_coeff (φ : A →+* R) (t : Finset ι) (y : ι → A) (m : ι → ℕ) (k i : ℕ) :
    (part t (φ ∘ y) m k).coeff i = φ ((part t y m k).coeff i) := by
  rw [part,← sites_map,coeff_map]
  rfl

theorem quart_map (φ : A →+* R) (t : Finset ι) (y : ι → A) (m : ι → ℕ) {k : ℕ}
    (hn : num t m k = 4) :
    let g := (part t y m k).coeff
    part t (φ ∘ y) m k = quart (φ (g 2)) (φ (g 1)) (φ (g 0)) (φ (g 3)) := by
  dsimp only
  have he := as_quart (part_monic t y m k) ((part_degree ..).trans hn)
  rw [part,← sites_map]
  unfold part at he
  conv_lhs => rw [he]
  simp only [part,quart,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]

theorem linear_map (φ : A →+* R) (t : Finset ι) (y : ι → A) (m : ι → ℕ) {k : ℕ}
    (hn : num t m k = 1) :
    part t (φ ∘ y) m k = X+C (φ ((part t y m k).coeff 0)) := by
  have he := as_linear (part_monic t y m k) ((part_degree ..).trans hn)
  rw [part,← sites_map]
  unfold part at he
  conv_lhs => rw [he]
  rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  rfl

theorem Exterior.lift [Nontrivial R] [CharP R 11] {l : A}
    (o : Exterior s t x m a d b η) (hd : Resolved t x y (sign m) u a d)
    (hs : Shape t m 4 1 0 4) (hc : (part t y m 3).coeff 3 = 0)
    (g : Configuration s x (sign m) u 11) (hp : ExactPowers s t x y m 1 l)
    (hu : IsUnit ((part t y m 3).coeff 0)) (φ : A →+* R) (ht : (φ η)^4 = 0) :
    let T := (part t y m 3).coeff
    let D := (part t y m 2).coeff
    let G := (part t y m 0).coeff
    Lift (φ (T 2)) (φ (T 1)) (φ (T 0)) (φ (D 0)) (φ (G 3)) (φ (G 2))
      (φ (G 1)) (φ (G 0)) (φ l) (φ η) := by
  have hT := quart_map φ t y m hs.triples
  dsimp only at hT
  rw [hc,map_zero φ] at hT
  have hG := quart_map φ t y m hs.extra
  have hD := linear_map φ t y m hs.doubles
  have hL : part t (φ ∘ y) m 1 = 1 := as_one (part_monic ..) ((part_degree ..).trans hs.singles)
  dsimp only at hG ⊢
  refine ⟨hu.map φ,?_,?_,?_,?_⟩
  · rw [← hT]
    exact part_monic ..
  · rw [← hT,part_degree,hs.triples]
  · rw [← hT,← hD,← hG,← hL]
    exact o.clock φ ht g hd hs
  rw [← hT,← hD]
  exact o.phase φ ht hd hs hp

end J2.TwoFiftyFive.Triple

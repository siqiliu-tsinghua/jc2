module

public import J2.LogBlock.Scale
public import J2.LogBlock.Mass
public import J2.Good.Initial

/-! # The first nontrivial scale of a centered pair and its residual equation -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}

open Good

def height (e p q : ℕ) := e+(p+q)-1

abbrev Index := ℕ ⊕ ℕ ⊕ Unit

def entry (P Q : O[X]) (b : O) : Index → O
  | .inl i => P.coeff i
  | .inr (.inl i) => Q.coeff i
  | .inr (.inr _) => b

def weight (e p q : ℕ) : Index → ℕ
  | .inl i => p-i
  | .inr (.inl i) => q-i
  | .inr (.inr _) => height e p q

def box (p q : ℕ) : Finset Index :=
  (Finset.range (p+1)).disjSum ((Finset.range (q+1)).disjSum Finset.univ)

theorem outside_box (P Q : O[X]) (b : O) (l : Index) (hl : l ∉ box P.natDegree Q.natDegree) :
    entry P Q b l = 0 := by
  rcases l with i|i|i <;> simp [box,entry] at *
  · exact coeff_eq_zero_of_natDegree_lt hl
  exact coeff_eq_zero_of_natDegree_lt hl

theorem small (hp : P.map red = X^P.natDegree) (hq : Q.map red = X^Q.natDegree)
    (hb : red b = 0) (l : Index) (hl : 0 < weight e P.natDegree Q.natDegree l) :
    red (entry P Q b l) = 0 := by
  rcases l with i|i|i <;> simp only [entry,weight] at *
  · rw [← coeff_map,hp,coeff_X_pow,ite_eq_right (by omega)]
  · rw [← coeff_map,hq,coeff_X_pow,ite_eq_right (by omega)]
  exact hb

/-- The first scale at which the rescaled source is visible or the
two reduced monic polynomials cease to be powers of the origin. -/
structure Zoom (e : ℕ) (P Q : O[X]) (b : O) (U : O[X]) where
  ρ : O
  d : O
  F : O[X]
  G : O[X]
  nz : ρ ≠ 0
  rz : red ρ = 0
  source : b = ρ^height e P.natDegree Q.natDegree*d
  first : Scale ρ P F
  second : Scale ρ Q G
  block : Block e F G d (stretch ρ U)
  active : red d = 0 → F.map red ≠ X^P.natDegree ∨ G.map red ≠ X^Q.natDegree

theorem Block.zoom [IsAlgClosed K] (h : Block e P Q b U)
    (hp : P.map red = X^P.natDegree) (hq : Q.map red = X^Q.natDegree)
    (hb : red b = 0) (hn : b ≠ 0) (hd : 0 < height e P.natDegree Q.natDegree) :
    Nonempty (Zoom e P Q b U) := by
  obtain ⟨ρ,v,hρ,hr,he,l,hl,h₁⟩ :=
    initial_on _ (weight e P.natDegree Q.natDegree) _ (outside_box P Q b) (small hp hq hb)
      ⟨.inr (.inr ()),hd,hn⟩
  obtain ⟨F,hF,hf⟩ := Scale.build (a := ρ) h.first (fun i => v (.inl i)) (fun i => he (.inl i))
  obtain ⟨G,hG,hg⟩ := Scale.build (a := ρ) h.second (fun i => v (.inr (.inl i)))
    (fun i => he (.inr (.inl i)))
  let d := v (.inr (.inr ()))
  have hb' : b = ρ^height e P.natDegree Q.natDegree*d := he (.inr (.inr ()))
  have hh : ρ*b = ρ^(e+(P.natDegree+Q.natDegree))*d := by
    unfold height at hd
    rw [hb',← mul_assoc,← pow_succ',height,Nat.sub_add_cancel (by omega)]
  refine ⟨⟨ρ,d,F,G,hρ,hr,hb',hF,hG,h.scale hρ hF hG hh,?_⟩⟩
  intro hz
  by_contra! h₀
  apply one_ne_zero (α := E)
  rw [← map_one red,← h₁]
  rcases l with i|i|⟨⟩ <;> simp only [weight] at hl
  · rw [← hf,← coeff_map,h₀.1,coeff_X_pow,ite_eq_right (by omega)]
  · rw [← hg,← coeff_map,h₀.2,coeff_X_pow,ite_eq_right (by omega)]
  exact hz

end J2.LogBlock

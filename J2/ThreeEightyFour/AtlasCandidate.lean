module

public import J2.ThreeEightyFour.AtlasReduction
public import J2.ThreeEightyFour.AtlasMarked

/-! # The necessary residue-field system for a long angle -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial TwoForty.Fifteen IsLocalRing

variable {K : Type*} [Field K] {A B T D E F G N P : K[X]} {J L u a c : K} {p q n : ℕ}

def Candidate (q : ℕ) (K : Type*) [Field K] : Prop :=
  ∃ (k u y b r : K) (A D L f U V Z w P T F : K[X]),
    Mark q k u y b r ∧ Marked A D L f U V Z w k u y b r ∧ A.natDegree = 2*q ∧ Lower q A D P T F

theorem Apex.candidate [IsAlgClosed K] [CharP K p] (ha : Apex q A D)
    (h : Lower q A D P T F) (hq : q = 6 ∨ q = 7) (hp : 40 < p) (n : (257:K) ≠ 0) :
    Candidate q K := by
  obtain ⟨L,f,U,V,H,hs⟩ := ha.blocks hq
  obtain ⟨e,Z,w,c,hc,hf,hl⟩ := hs.pivot hp
  obtain ⟨g,R,d,t,hg⟩ := hc.ladder hp
  obtain ⟨s,i,k,u,y,b,r,L',f',U',V',Z',w',h₁,h₂,hm,ht⟩ := hg.marked hs hf hl hp n
  have hn := h.zoomed h₁ (pow_ne_zero 2 h₂) (pow_ne_zero 3 h₂) one_ne_zero
  exact ⟨k,u,y,b,r,_,_,L',f',U',V',Z',w',_,_,_,hm,ht,zoom_exact h₁ (pow_ne_zero 2 h₂) ha.da,hn⟩

theorem System.candidate [IsAlgClosed K] [CharZero K] (h : System q A B T D E F G a c L u J)
    (hq : q = 6 ∨ q = 7) (hp : Nat.Prime p) (hn : 42 < p) (h257 : ¬ p ∣ 257) :
    ∃ O : ValuationSubring K, CharP (ResidueField O) p ∧ Candidate q (ResidueField O) := by
  obtain ⟨O,ho⟩ := Good.over_prime K hp
  have := Good.closed_residue O
  obtain ⟨A',D',P',T',F',ha,ht⟩ := h.reduce (O := O) hq (by omega : 6*q < p)
  have h₀ : (257:ResidueField O) ≠ 0 := by
    have h' : ((257:ℕ):ResidueField O) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff (ResidueField O) p]
      exact h257
    exact_mod_cast h'
  exact ⟨O,ho,ha.candidate ht hq (by omega : 40 < p) h₀⟩

end J2.ThreeEightyFour.Atlas

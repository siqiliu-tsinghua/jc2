module

public import J2.ElevenFive.System
public import J2.Good.Closed

/-! # Integral models with a nonzero weighted specialization -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial Good IsLocalRing

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


def Active {R : Type*} [CommRing R] (p N Z W : R[X]) (c d : R) :=
  p ≠ 0 ∨ N ≠ 0 ∨ Z ≠ 0 ∨ W ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0

variable {O : ValuationSubring K} [IsAlgClosed K] {W : K[X]}
local notation "E" => ResidueField O

theorem Packet.weighted (h : Packet f p N Z W c d) (O : ValuationSubring K) :
    ∃ (v : K) (p' N' Z' W' : Polynomial (ResidueField O)) (c' d' : ResidueField O),
      v ≠ 0 ∧ RedPoly O (C v*p) p' ∧ RedPoly O (C v*N) N' ∧ RedPoly O (C (v^2)*Z) Z' ∧
        RedPoly O (C (v^2)*W) W' ∧ Red O (v*c) c' ∧ Red O (v^2*d) d' ∧
        Active p' N' Z' W' c' d' := by
  let t : Fin 6 → K[X] := ![p,N,Z,W,C c,C d]
  let w : Fin 6 → ℕ := ![1,1,2,2,1,2]
  have hp : t 0 ≠ 0 := fun hh => h.unit (by rw [show p = 0 from hh,coeff_zero])
  obtain ⟨v,y,hv,hy,i,hi⟩ := weighted_family O t w (by decide) ⟨0,hp⟩
  have h₀ : RedPoly O (C (v^1)*p) (y 0) := hy 0
  have h₁ : RedPoly O (C (v^1)*N) (y 1) := hy 1
  have h₄ : RedPoly O (C (v^1)*C c) (y 4) := hy 4
  have h₅ : RedPoly O (C (v^2)*C d) (y 5) := hy 5
  rw [pow_one] at h₀ h₁ h₄
  rw [← map_mul] at h₄ h₅
  obtain ⟨hc,hc'⟩ := h₄.of_const
  obtain ⟨hd,hd'⟩ := h₅.of_const
  refine ⟨v,_,_,_,_,_,_,hv,h₀,h₁,hy 2,hy 3,hc,hd,?_⟩
  unfold Active
  by_contra! he
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅⟩ := he
  rw [e₄,map_zero] at hc'
  rw [e₅,map_zero] at hd'
  fin_cases i <;> contradiction

theorem Packet.model_with_d {F₀ : Polynomial O} (h : Packet (F₀.map O.subtype) p N Z W c d)
    (hf : F₀.coeff 0 = 1) :
    ∃ (p N Z W : Polynomial O) (c d' : O), System F₀ p N Z W c d' ∧
      Active (p.map (residue O)) (N.map (residue O)) (Z.map (residue O))
        (W.map (residue O)) (residue O c) (residue O d') ∧ (d = 0 → d' = 0) := by
  obtain ⟨v,_,_,_,_,_,_,hv,⟨P,hP,rfl⟩,⟨L,hL,rfl⟩,⟨U,hU,rfl⟩,⟨V,hV,rfl⟩,
    ⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,hn⟩ := h.weighted O
  change O.subtype a = _ at ha
  change O.subtype b = _ at hb
  refine ⟨P,L,U,V,a,b,System.of_map O.subtype O.subtype_injective ?_,hn,?_⟩
  · rw [hP,hL,hU,hV,ha,hb]
    have hh := h.scale one_ne_zero hv
    rw [map_one,one_mul,one_mul,one_mul] at hh
    exact hh.system (by rw [coeff_map,hf,map_one])
  intro hd
  exact O.subtype_injective (by rw [hb,hd,mul_zero,map_zero])

theorem Packet.model {F₀ : Polynomial O} (h : Packet (F₀.map O.subtype) p N Z W c d)
    (hf : F₀.coeff 0 = 1) :
    ∃ (p N Z W : Polynomial O) (c d : O), System F₀ p N Z W c d ∧
      Active (p.map (residue O)) (N.map (residue O)) (Z.map (residue O))
        (W.map (residue O)) (residue O c) (residue O d) := by
  obtain ⟨P,L,U,V,a,b,hs,hn,_⟩ := h.model_with_d hf
  exact ⟨P,L,U,V,a,b,hs,hn⟩

end J2.ElevenFive

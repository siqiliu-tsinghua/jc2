module

public import J2.ElevenThird.Combined

/-! # Integral normalization retaining the third constraint over the fraction field -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


variable {O : ValuationSubring K} [IsAlgClosed K]

def Compatible (s : Setup O) :=
  Reversed (s.f.map O.subtype) (s.p.map O.subtype) (s.N.map O.subtype) (s.W.map O.subtype)
    (O.subtype s.c) (O.subtype s.d)

theorem Combined.model {F₀ : Polynomial O} (h : Combined (F₀.map O.subtype) p N Z W c d)
    (hf : F₀.coeff 0 = 1) :
    ∃ (p N Z W : Polynomial O) (c d : O), System F₀ p N Z W c d ∧
      Active (p.map (residue O)) (N.map (residue O)) (Z.map (residue O))
        (W.map (residue O)) (residue O c) (residue O d) ∧
      Reversed (F₀.map O.subtype) (p.map O.subtype) (N.map O.subtype) (W.map O.subtype)
        (O.subtype c) (O.subtype d) := by
  obtain ⟨v,_,_,_,_,_,_,hv,⟨P,hP,rfl⟩,⟨L,hL,rfl⟩,⟨U,hU,rfl⟩,⟨V,hV,rfl⟩,
    ⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,hn⟩ := h.toPacket.weighted O
  change O.subtype a = _ at ha
  change O.subtype b = _ at hb
  have hh := h.scale one_ne_zero hv
  rw [map_one,one_mul,one_mul,one_mul,← hP,← hL,← hU,← hV,← ha,← hb] at hh
  exact ⟨P,L,U,V,a,b,System.of_map O.subtype O.subtype_injective
    (hh.toPacket.system (by rw [coeff_map,hf,map_one])),hn,hh.third⟩

variable (O : ValuationSubring K)
local notation "E" => ResidueField O
local notation "red" => residue O

theorem setup [CharZero K] [CharP E 29] (h : Pure f g J)
    (hs : ExistsCombined f) : ∃ s : Setup O, Compatible s := by
  let := closed_residue O
  obtain ⟨a,F,G,l,ha,hF,hG,ht⟩ := h.reduce red
  obtain ⟨b,t,hb,hm⟩ := ht.classify
  obtain ⟨x,hx⟩ := residue_surjective b
  have hr : Red O (O.subtype x) b := ⟨x,rfl,hx⟩
  have hy : O.subtype x ≠ 0 := fun he => hb (hr.of_eq_zero he)
  have hf : RedPoly O (Good.dilate a f) (F.map red) := ⟨F,hF,rfl⟩
  have hg : RedPoly O (Good.dilate a g) (G.map red) := ⟨G,hG,rfl⟩
  obtain ⟨F',h₁,h₁'⟩ := hf.dilate hr
  obtain ⟨G',h₂,_⟩ := hg.dilate hr
  have hu := (h.change ha).change hy
  have hv := (hs.change ha).change hy
  rw [← h₁,← h₂] at hu
  rw [← h₁] at hv
  obtain ⟨p,N,Z,W,c,d,hp⟩ := hv
  have h₀ := hu.f0
  rw [coeff_map,← map_one O.subtype] at h₀
  obtain ⟨p',N',Z',W',c',d',hs',ha',hr'⟩ := hp.model (O.subtype_injective h₀)
  exact ⟨⟨F',G',p',N',Z',W',c',d',_,t,hu,h₁'.symm ▸ hm,hs',ha'⟩,hr'⟩

end J2.ElevenThird

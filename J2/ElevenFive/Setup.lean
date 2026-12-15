module

public import J2.ElevenFive.Model
public import J2.ElevenFive.Classify
public import J2.ElevenFive.Read

/-! # Simultaneous normalization of the angular and variational equations -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial Good IsLocalRing

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


theorem Pure.change (h : Pure f g J) (ha : a ≠ 0) :
    Pure (Good.dilate a f) (Good.dilate a g) (J*a^29) := by
  have he : GD.theta 5 3 (Good.dilate a f) (Good.dilate a g) = C (J*a^29)*X^29 := by
    rw [← bracket_eq,bracket_dilate,bracket_eq,h.eqn,map_mul,dilate_C,map_pow,dilate_X,mul_pow,
      map_mul,map_pow,mul_assoc]
  have hn := mul_ne_zero h.jn (pow_ne_zero 29 ha)
  have hd := GD.theta_le 5 3 (Good.dilate a f) (Good.dilate a g)
  rw [he,natDegree_C_mul hn,natDegree_X_pow] at hd
  have df := (dilate_degree f a).trans h.df.le
  have dg := (dilate_degree g a).trans h.dg.le
  exact ⟨by simp [coeff_dilate,h.f0],by simp [coeff_dilate,h.g0],by omega,by omega,hn,he⟩

def Solution (f : K[X]) := ∃ p N Z W c d, Packet f p N Z W c d

theorem Solution.change (h : Solution f) (ha : a ≠ 0) : Solution (Good.dilate a f) := by
  obtain ⟨p,N,Z,W,c,d,h⟩ := h
  have hh := h.change ha one_ne_zero one_ne_zero
  rw [map_one,one_mul] at hh
  exact ⟨_,_,_,_,_,_,hh⟩

theorem Data.solution [CharZero K] [IsAlgClosed K] {P Q R : Plane K} (h : Data P Q R f J) :
    ∃ (f g : K[X]) (κ : K), Pure f g κ ∧ Solution f := by
  obtain ⟨A,B,p,N,Z,W,c,d,ha,hp⟩ := h.extract
  have hu := (rev_normal ha.da (by decide)).1
  exact ⟨_,_,_,ha.pure,_,_,_,_,_,_,(hp.reverse ha.za).scale hu one_ne_zero⟩

variable (O : ValuationSubring K)
local notation "E" => ResidueField O
local notation "red" => residue O

structure Setup where
  f : Polynomial O
  g : Polynomial O
  p : Polynomial O
  N : Polynomial O
  Z : Polynomial O
  W : Polynomial O
  c : O
  d : O
  J : K
  t : E
  pure : Pure (f.map O.subtype) (g.map O.subtype) J
  mark : Mark (f.map red) t
  system : System f p N Z W c d
  active : Active (p.map red) (N.map red) (Z.map red) (W.map red) (red c) (red d)

theorem Pure.setup_packet {W : K[X]} [CharZero K] [IsAlgClosed K] [CharP E 29] (h : Pure f g J)
    (hs : Packet f p N Z W c d) : ∃ S : Setup O, d = 0 → S.d = 0 := by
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
  have hv := (hs.change ha one_ne_zero one_ne_zero).change hy one_ne_zero one_ne_zero
  simp only [map_one,one_mul] at hv
  rw [← h₁,← h₂] at hu
  rw [← h₁] at hv
  have h₀ := hu.f0
  rw [coeff_map,← map_one O.subtype] at h₀
  obtain ⟨p',N',Z',W',c',d',hs',ha',hd⟩ := hv.model_with_d (O.subtype_injective h₀)
  refine ⟨⟨F',G',p',N',Z',W',c',d',_,t,hu,h₁'.symm ▸ hm,hs',ha'⟩,fun he => hd (by simp [he])⟩

theorem Pure.setup [CharZero K] [IsAlgClosed K] [CharP E 29] (h : Pure f g J)
    (hs : Solution f) : Nonempty (Setup O) := by
  obtain ⟨p,N,Z,W,c,d,hp⟩ := hs
  obtain ⟨S,_⟩ := h.setup_packet O hp
  exact ⟨S⟩

end J2.ElevenFive

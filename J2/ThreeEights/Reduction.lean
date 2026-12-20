module

public import J2.ThreeEights.Fifth

/-! # The common leading coefficient at three sevenfold sites -/

@[expose] public section
noncomputable section
namespace J2.ThreeEights
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open Good IsLocalRing Check OneSixtyEight.Seven Seven348.Triple

variable {σ τ : ℕ → K} {O : ValuationSubring K} {e : ResidueField O} {x y c : K}

def angle (σ : ℕ → K) := value σ 101*value σ 197/17

structure Signal (κ a u : K) (σ : ℕ → K) : Prop where
  unit : a ≠ 0
  frame : Frame σ
  same : value σ 257 = value σ 263
  law : u^85*a^102*(angle σ)^20 = κ*value σ 257^85

theorem Signal.read [CharZero K] [CharP (ResidueField O) 17]
    (h : Signal κ a u σ) (g : Signal κ b v τ)
    (hm : Packed.monicVal (169*c) Conjugate.terms = 0) (hc : Red O c 7)
    (h₀ : c ≠ value σ 257) (h₁ : c ≠ value τ 257)
    (hk : κ ≠ 0) (ht : a = t*b) (hr : Red O t e) :
    Red O ((v/u)^85) (e^102) := by
  obtain ⟨hs,_,hi⟩ := Conjugate.marks hm hc h₀ h.frame h.same
  obtain ⟨hg,_,hj⟩ := Conjugate.marks hm hc h₁ g.frame g.same
  have hn : (8:ResidueField O) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 17]; decide
  have hl : (7:ResidueField O) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 17]; decide
  have hu : u ≠ 0 := by
    intro hz
    have := h.law
    simp [hz,hk,hs.ne hn] at this
  refine (((hr.pow 102).mul (hi.pow 20)).mul (hg.pow 85)).solve
    ((hj.pow 20).mul (hs.pow 85)) (mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hn))
    ?_ (by ring)
  change angle τ ^20*value σ 257^85*(v/u)^85 = t^102*angle σ^20*value τ 257^85
  apply mul_left_cancel₀ (show κ*b^102 ≠ 0 from mul_ne_zero hk (pow_ne_zero _ g.unit))
  have he := h.law
  rw [ht] at he
  field_simp
  linear_combination value σ 257^85*g.law-value τ 257^85*he

theorem read_position [CharP (ResidueField O) 17] (ht : locus t = 0) :
    ∃ e, Red O t e ∧ locus e = 0 := by
  let l : List ℤ := [7,21,15,-5,15,21,7]
  have h : Horner.val t l = 0 := by
    norm_num [l,Horner.val]
    unfold locus at ht
    linear_combination ht
  obtain ⟨r,hr,he⟩ := Horner.reduce_root (A := O) h (by
    norm_num [l,Horner.val]
    change (7:ResidueField O) ≠ 0
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 17]; decide)
  refine ⟨r,hr,?_⟩
  norm_num [l,Horner.val] at he
  unfold locus
  linear_combination he

theorem descend [CharP K 17] (h : a^85 = b^102) : a^5 = b^6 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply (frobenius K 17).injective
  rw [frobenius_def,frobenius_def,← pow_mul,← pow_mul]
  exact h


theorem no_cancel [CharZero K] [IsAlgClosed K] (hk : κ ≠ 0)
    (ht : locus t = 0) (hb : a = t*b) (hc : a = -(1+t)*c)
    (hs : ∃ σ, Signal κ a u σ) (hg : ∃ σ, Signal κ b v σ) (hi : ∃ σ, Signal κ c w σ)
    (he : u+v+w = 0) : False := by
  obtain ⟨α,p⟩ := hs
  obtain ⟨β,q⟩ := hg
  obtain ⟨γ,r⟩ := hi
  have hcard : ({value α 257,value β 257,value γ 257} : Finset K).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
  obtain ⟨O,d,ho,hn,hm,hd⟩ := Conjugate.place hcard
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  obtain ⟨e,hh,hs⟩ := read_position (O := O) ht
  obtain ⟨x,hx,hv⟩ := (p.read q hm hd hn.1 hn.2.1 hk hb hh).root (by decide)
  have hw := p.read r hm hd hn.1 hn.2.2 hk hc (((Red.one O).add hh).neg)
  have hu : u ≠ 0 := by
    intro hz
    have hf : value α 257 ≠ 0 := p.frame.fourth
    have := p.law
    simp [hz,hk,hf] at this
  rw [show w/u = -(1+v/u) by field_simp; linear_combination he] at hw
  have hy := ((((Red.one O).add hx).neg).pow 85).unique hw
  have hj := descend hy
  rw [neg_pow,neg_pow] at hj
  norm_num at hj
  exact fifth hs (descend hv) (by linear_combination -hj)

end J2.ThreeEights

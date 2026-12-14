module

public import J2.GD.Triples.Reduce

/-! # Integral equations for cancellation of the three fifth roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive.Triple
open IsLocalRing

variable {K : Type*} [Field K] {r x y z a b c : K}

def node {R : Type*} [CommRing R] (r x : R) :=
  x^3+7*x^2+r*x+(2*r-21)

def label {R : Type*} [CommRing R] (a : R) := a^2-3*a+1029

def block {R : Type*} [CommRing R] (a y z : R) := a*(y*z)^4*(y-z)^8

def obstruction {R : Type*} [CommRing R] (x y z a b c : R) :=
  GD.Triples.test (block a y z) (block b z x) (block c x y)

structure Witness (r x y z a b c : K) : Prop where
  shape : r = 14 ∨ r = 21
  sum : x+y+z+7 = 0
  root₁ : node r x = 0
  root₂ : node r y = 0
  root₃ : node r z = 0
  mark₁ : label a = 0
  mark₂ : label b = 0
  mark₃ : label c = 0
  vanish : obstruction x y z a b c = 0

theorem Witness.transport {F B : Type*} [Field F] [CommRing B]
    (φ : B →+* K) (ψ : B →+* F) (hi : Function.Injective φ)
    (r x y z a b c : B)
    (h : Witness (φ r) (φ x) (φ y) (φ z) (φ a) (φ b) (φ c)) :
    Witness (ψ r) (ψ x) (ψ y) (ψ z) (ψ a) (ψ b) (ψ c) := by
  obtain ⟨hs,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  simp only [node,label,obstruction,GD.Triples.test,block,← map_zero φ,← map_ofNat φ,
    ← map_pow φ,← map_mul φ,← map_add φ,← map_sub φ,hi.eq_iff]
    at hs h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  constructor
  · rcases hs with rfl|rfl <;> simp [map_ofNat]
  all_goals
    simp only [node,label,obstruction,GD.Triples.test,block,← map_zero ψ,← map_ofNat ψ,
      ← map_pow ψ,← map_mul ψ,← map_add ψ,← map_sub ψ]
    apply congrArg ψ
    assumption

theorem Witness.special (h : Witness r x y z a b c) (A : ValuationSubring K) :
    ∃ r x y z a b c : ResidueField A, Witness r x y z a b c := by
  have hr : r ∈ A := by
    rcases h.shape with he|he
    · rw [he]; exact ofNat_mem A 14
    · rw [he]; exact ofNat_mem A 21
  have hx {t : K} (ht : node r t = 0) : t ∈ A :=
    GD.Triples.integral_root (ofNat_mem A 7) hr
      (sub_mem (mul_mem (ofNat_mem A 2) hr) (ofNat_mem A 21)) ht
  have hm {t : K} (ht : label t = 0) : t ∈ A := by
    apply GD.Triples.integral_root (neg_mem (ofNat_mem A 3)) (ofNat_mem A 1029) A.zero_mem
    unfold label at ht
    linear_combination t*ht
  exact ⟨_,_,_,_,_,_,_,transport (algebraMap A K) (residue A)
    (fun _ _ h => Subtype.ext h) ⟨r,hr⟩ ⟨x,hx h.root₁⟩ ⟨y,hx h.root₂⟩ ⟨z,hx h.root₃⟩
      ⟨a,hm h.mark₁⟩ ⟨b,hm h.mark₂⟩ ⟨c,hm h.mark₃⟩ h⟩

end J2.TwoFortyFive.Triple

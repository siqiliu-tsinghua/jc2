module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualQuartics

/-! # The two scales when an inverse multiplier dominates the root perturbation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

variable {δ : K} {I J : ResidueField O}

variable {ε : K} {R : ResidueField O}


variable {η : Point (ResidueField O)}

namespace Far

/-- A uniform normalization for ordinary (unweighted) coordinates. -/
theorem choose [IsAlgClosed K] (w : ℕ → K)
    (hw : ∀ i < n, Red O (w i) 0) (hn : ∃ i < n, w i ≠ 0) :
    ∃ p : K, ∃ x : ℕ → ResidueField O, p ≠ 0 ∧ Red O p⁻¹ 0 ∧
      (∀ i < n, Red O (p*w i) (x i)) ∧ ∃ i < n, x i ≠ 0 := by
  simpa only [pow_one] using weigh w (fun _ => 1) hw (fun _ _ => by decide) hn

def poles (ξ : Point K) (δ : K) : ℕ → K
  | 0 => ξ.j
  | 1 => ξ.k
  | _ => δ⁻¹^2

structure Large (O : ValuationSubring K) (ξ : Point K) (δ p : K)
    (I J : ResidueField O) : Prop where
  nz : p ≠ 0
  small : Red O p⁻¹ 0
  gap : Red O (p*δ⁻¹^2) 0
  i : Red O (p*ξ.j) I
  j : Red O (p*ξ.k) J
  active : I = 0 → J = 0 → False

theorem large [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (st : Stage O h v z ξ δ S T A B F) : ∃ p I J, Large O ξ δ p I J := by
  have hw : ∀ i < 3, Red O (poles ξ δ i) 0 := by
    intro i hi
    interval_cases i
    · exact st.src.small.2.2.2.2.2.1
    · exact st.src.small.2.2.2.2.2.2
    simpa only [poles,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using st.small.pow 2
  obtain ⟨p,x,hp,hs,hx,i,hi,hn⟩ := choose _ hw ⟨2,by decide,pow_ne_zero _ (inv_ne_zero st.nz)⟩
  have hg : Red O (p*δ⁻¹^2) (x 2) := hx 2 (by decide)
  have hi' : Red O (p*ξ.j) (x 0) := hx 0 (by decide)
  have hj' : Red O (p*ξ.k) (x 1) := hx 1 (by decide)
  have hz : x 2 = 0 := by
    by_contra h₂
    have hd := st.nz
    exact st.not_bounded
      (hi'.solve (x:=δ^2*ξ.j) (r:=x 0/x 2) hg h₂ (by field_simp) (by field_simp))
      (hj'.solve (x:=δ^2*ξ.k) (r:=x 1/x 2) hg h₂ (by field_simp) (by field_simp))
  rw [hz] at hg
  exact ⟨p,x 0,x 1,hp,hs,hg,hi',hj',fun h₀ h₁ => hn (by interval_cases i <;> assumption)⟩

def entries (ξ : Point K) (δ : K) : ℕ → K
  | 0 => ξ.s^2
  | 1 => ξ.t
  | 2 => ξ.a
  | 3 => ξ.b
  | 4 => ξ.c
  | _ => δ⁻¹^4

/-- The first five residues use a common scale for s² and the four
transverse coordinates. The last two use the larger of the two inverse multipliers. -/
structure Frame (O : ValuationSubring K) (h : K[X]) (v z : K) (ξ : Point K) (δ p e : K)
    (S T A B : ResidueField O) (F : Polynomial (ResidueField O))
    (η : Point (ResidueField O)) (R : ResidueField O) : Prop where
  st : Stage O h v z ξ δ S T A B F
  big : Large O ξ δ p η.j η.k
  nz : e ≠ 0
  small : Red O e⁻¹ 0
  s : Red O (e*ξ.s^2) η.s
  t : Red O (e*ξ.t) η.t
  a : Red O (e*ξ.a) η.a
  b : Red O (e*ξ.b) η.b
  c : Red O (e*ξ.c) η.c
  last : Red O (e*δ⁻¹^4) R
  active : η.s = 0 → η.t = 0 → η.a = 0 → η.b = 0 → η.c = 0 → R = 0 → False

theorem frame [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (st : Stage O h v z ξ δ S T A B F) : ∃ p e η R, Frame O h v z ξ δ p e S T A B F η R := by
  obtain ⟨p,I,J,big⟩ := large st
  obtain ⟨hs,ht,ha,hb,hc,-⟩ := st.src.small
  have hw : ∀ i < 6, Red O (entries ξ δ i) 0 := by
    intro i hi
    interval_cases i
    · simpa [entries] using hs.pow 2
    · exact ht
    · exact ha
    · exact hb
    · exact hc
    simpa [entries] using st.small.pow 4
  obtain ⟨e,x,he,h₀,hx,i,hi,hn⟩ := choose _ hw ⟨5,by decide,pow_ne_zero _ (inv_ne_zero st.nz)⟩
  exact ⟨p,e,⟨x 0,x 1,x 2,x 3,x 4,I,J⟩,x 5,st,big,he,h₀,hx 0 (by decide),hx 1 (by decide),
    hx 2 (by decide),hx 3 (by decide),hx 4 (by decide),hx 5 (by decide),
    fun a b c d f g => hn (by interval_cases i <;> assumption)⟩

end Far

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven

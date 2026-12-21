module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualAxis

/-! # Weighted normalization along the remaining second direction -/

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

/-- A weighted normalization of a nonzero list of infinitesimals. -/
theorem weigh [IsAlgClosed K] (w : ℕ → K) (k : ℕ → ℕ)
    (hw : ∀ i < n, Red O (w i) 0) (hk : ∀ i < n, 0 < k i) (hn : ∃ i < n, w i ≠ 0) :
    ∃ ε : K, ∃ x : ℕ → ResidueField O, ε ≠ 0 ∧ Red O ε⁻¹ 0 ∧
      (∀ i < n, Red O (ε^k i*w i) (x i)) ∧ ∃ i < n, x i ≠ 0 := by
  obtain ⟨l,hl,he⟩ := hn
  obtain ⟨ε,hε,hm,i,hi⟩ := weighted O (fun i : Fin n => w i) (fun i => k i)
    (fun i => hk i i.isLt) ⟨⟨l,hl⟩,he⟩
  have hx : ε ∉ O := by
    intro hc
    obtain ⟨A,hA⟩ := Red.exists_of_mem hc
    have ht := (hw i i.isLt).mul (hA.pow (k i))
    exact zero_ne_one (α:=ResidueField O) (by simpa only [zero_mul] using ht.eq (Red.one O) hi)
  let W (j : Fin n) : O := ⟨w j*ε^k j,hm j⟩
  let x (j : ℕ) := if hj : j < n then IsLocalRing.residue O (W ⟨j,hj⟩) else 0
  exact ⟨ε,x,hε,Red.reciprocal hx,
    fun j hj => ⟨W ⟨j,hj⟩,mul_comm _ _,by simp [x,hj]⟩,i,i.isLt,
    by simp [x,i.isLt,show W i = 1 from Subtype.ext hi]⟩

def axisList (ξ : Point K) : ℕ → K
  | 0 => ξ.t
  | 1 => ξ.a/ξ.t
  | 2 => ξ.b/ξ.t
  | 3 => ξ.c/ξ.t
  | _ => ξ.j/ξ.t

def powers : ℕ → ℕ
  | 0 | 1 => 1
  | 2 | 3 => 2
  | _ => 3

structure Zoom (O : ValuationSubring K) (ξ : Point K) (ε : K)
    (R A B Q I : ResidueField O) : Prop where
  nz : ε ≠ 0
  tn : ξ.t ≠ 0
  small : Red O ε⁻¹ 0
  x : Red O (ε*ξ.t) R
  s : Red O (ξ.s/ξ.t) 0
  a : Red O (ε*(ξ.a/ξ.t)) A
  b : Red O (ε^2*(ξ.b/ξ.t)) B
  c : Red O (ε^2*(ξ.c/ξ.t)) Q
  j : Red O (ε^3*(ξ.j/ξ.t)) I
  k : Red O (ε^3*(ξ.k/ξ.t)) 0
  active : R = 0 → A = 0 → B = 0 → Q = 0 → I = 0 → False

namespace Axis
variable (ax : Axis O h v z ξ δ T F)
include ax

theorem tn : ξ.t ≠ 0 := by
  have hn := ax.stage.first.t.ne ax.active
  exact right_ne_zero_of_mul hn

theorem ratio_zero (he : Red O (δ^2*a) 0) : Red O (a/ξ.t) 0 :=
  he.solve ax.stage.first.t ax.active (by have ht := ax.tn; field_simp) (by ring)

theorem zoom [IsAlgClosed K] [CharP (ResidueField O) 7] : ∃ ε R A B Q I, Zoom O ξ ε R A B Q I := by
  have hw : ∀ i < 5, Red O (axisList ξ i) 0 := by
    have hd := ax.stage.first
    intro i hi
    interval_cases i
    · exact ax.stage.src.small.2.1
    · exact ax.ratio_zero hd.a
    · exact ax.ratio_zero hd.b
    · exact ax.ratio_zero hd.c
    exact ax.ratio_zero ax.left
  have hk : ∀ i < 5, 0 < powers i := by intro i hi; interval_cases i <;> decide
  obtain ⟨ε,x,hε,hs,hx,i,hi,hn⟩ := weigh (axisList ξ) powers hw hk ⟨0,by decide,ax.tn⟩
  have h₄ : Red O (ε^3*(ξ.j/ξ.t)) (x 4) := hx 4 (by decide)
  refine ⟨ε,x 0,x 1,x 2,x 3,x 4,hε,ax.tn,hs,?_,ax.ratio_zero ax.stage.first.s,?_,
    hx 2 (by decide),hx 3 (by decide),h₄,?_,?_⟩
  · simpa only [powers,axisList,pow_one] using hx 0 (by decide)
  · simpa only [powers,axisList,pow_one] using hx 1 (by decide)
  · have h₀ := ax.joint.ne (mul_ne_zero (char_ne 4 (by decide)) (pow_ne_zero _ ax.active))
    have hj : ξ.j ≠ 0 := by intro h; simp [h] at h₀
    convert h₄.mul ax.ratio using 1
    · have ht := ax.tn
      field_simp
    ring
  intro h₀ h₁ h₂ h₃ h₄'
  exact hn (by interval_cases i <;> assumption)

end Axis

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven

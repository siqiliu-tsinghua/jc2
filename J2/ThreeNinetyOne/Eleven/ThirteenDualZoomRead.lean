module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualWeight

/-! # Leading terms after the second scaling along the surviving axis -/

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


def sumTerms (g : Mon → K) : Terms → K
  | [] => 0
  | (m,j)::r => (j:K)*g m+sumTerms g r

theorem limit_crop {keep : Mon → Bool} {g : Mon → ResidueField O}
    (hr : ∀ p ∈ τ, Red O (d*ξ.value p.1) (if keep p.1 then g p.1 else 0)) :
    Red O (d*Seven.coeffs ξ τ) (sumTerms g (crop keep τ)) := by
  induction τ with
  | nil => simpa [crop,Seven.coeffs,sumTerms] using Red.zero O
  | cons a l ih =>
    obtain ⟨m,k⟩ := a
    have hx := hr (m,k) List.mem_cons_self
    have hy := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    simp only [crop,List.filter_cons,Seven.coeffs,mul_add] at *
    convert ((Red.nat O k).mul hx).add hy using 1
    · ring
    split <;> simp [sumTerms]

namespace Zoom

def valid (n k : ℕ) (τ : Terms) := ∀ p ∈ τ, n ≤ level p.1 ∧ n+k ≤ order p.1

instance (n k : ℕ) (τ : Terms) : Decidable (valid n k τ) := by unfold valid; infer_instance

def keep (w : ℕ) (m : Mon) := decide (order m = w ∧ m.1 = 0 ∧ m.2.2.2.2.2.2 = 0)

def lead (n : ℕ) (x a b c p : K) (m : Mon) :=
  x^(level m-n)*(axisPoint a b c p).value m

variable (zz : Zoom O ξ ε R A B Q I)
include zz

theorem read (hh : valid n k (rhs i)) :
    Red O (factor ξ ε n k*out ξ i)
      (sumTerms (lead n R A B Q I) (crop (keep (n+k)) (rhs i))) := by
  apply limit_crop
  intro p hp
  obtain ⟨hn,hk⟩ := hh p hp
  have ht := zz.at_level p.1 hn hk
  simp only [keep,decide_eq_true_eq]
  split
  · next he => simpa only [he.1,Nat.sub_self,pow_zero,mul_one,lead] using ht
  next he =>
    rcases hk.eq_or_lt with hd | hd
    · by_cases h₁ : p.1.1 = 0
      · have h₂ : p.1.2.2.2.2.2.2 ≠ 0 := fun h₂ => he ⟨hd.symm,h₁,h₂⟩
        simpa only [Point.value,axisPoint,zero_pow h₂,mul_zero] using ht
      simpa only [Point.value,axisPoint,zero_pow h₁,zero_mul,mul_zero] using ht
    exact zz.omit_term p.1 hn hd

end Zoom

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem Source.cross_zero (y : Source O h v z ξ) (pr : Precision O h ξ d)
    (hb : Red O (d*out ξ 59) D) : Red O (d*out ξ 58) 0 := by
  convert (y.resonance pr).sub ((y.velocity.sub (Red.one O)).mul hb) using 1 <;> ring

namespace Axis
variable (ax : Axis O h v z ξ δ T F) (zz : Zoom O ξ ε R A B Q I)
include ax zz

theorem limit (hk : 2+k ≤ 6) (hi : i < 10) (hh : Zoom.valid 2 k (rhs (42+i))) :
    sumTerms (Zoom.lead 2 R A B Q I) (crop (Zoom.keep (2+k)) (rhs (42+i))) = 0 :=
  (zz.read hh).unique (ax.stage.src.response (ax.precision zz (by decide) hk) hi)

theorem cross (ha : Zoom.valid 1 2 (rhs 58)) (hb : Zoom.valid 1 2 (rhs 59)) :
    sumTerms (Zoom.lead 1 R A B Q I) (crop (Zoom.keep (1+2)) (rhs 58)) = 0 :=
  (zz.read ha).unique (ax.stage.src.cross_zero
    (ax.precision zz (by decide) (by decide)) (zz.read hb))

end Axis

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven

module

public import J2.ThreeNinetyOne.Eleven.ThirteenLower

/-! # Repacking intermediate products in the sixth layer -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed Check.LinearMod
namespace Jet.Last

variable {δ : K} {ξ : Point K} {γ : Mode} {x : ℕ → ResidueField O}

abbrev Layer := Wide.Layer layout

def compact (f : ℕ → Terms) (i : ℕ) : Layer := input (f i) (lit 0)

def expected (r : Layer) (u : ℕ) :=
  Wide.digit r.ref 0 / 7 % 7 +
  16*(Wide.digit r.ref (index (left .cube)) % 7) + 256*u

def Reads (r : Layer) (u : ℕ) :=
  Valid .cube 3 r (expected r u) ∧ packed (fun _ => expected r u) 0 2 = u

instance (r : Layer) (u : ℕ) : Decidable (Reads r u) := by unfold Reads; infer_instance

variable {fr : Frame .cube O ξ (δ^6) 3 x}

theorem single_action (row : ℕ → ℕ) (h0 : x 0 = 0) (h1 : x 1 = 0) :
    action 3 (packed row) x 0 = (packed row 0 2:ResidueField O)*x 2 := by
  simp only [action,Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,mul_zero,zero_add]

theorem read [CharP (ResidueField O) 7] {r : Layer} (ht : Tracks fr r a)
    (h0 : x 0 = 0) (h1 : x 1 = 0) (he : Reads r i) : Red O (δ^6*a) (i*x 2) := by
  have hr := Jet.eval (M:=fun _ => expected r i) (i:=0) ht he.1
  rw [single_action _ h0 h1,he.2,Int.cast_natCast] at hr
  exact hr

theorem refresh [CharP (ResidueField O) 7] {r : Layer} {t : Terms}
    (hδ : δ ≠ 0) (hs : Red O δ⁻¹ 0) (h0 : x 0 = 0) (h1 : x 1 = 0)
    (ht : Tracks fr r a) (hv : Reads (r-input t (lit 0)) 0) :
    Tracks fr (input t (lit 0)) a := by
  have hf : Tracks fr (input t (lit 0)) (coeffs ξ t) := fixed fr rfl
  have hh : Red O (δ^6*(a-coeffs ξ t)) 0 := by
    simpa only [Nat.cast_zero,zero_mul] using read (ht.sub hf) h0 h1 hv
  apply hf.replace _ hh
  simpa only [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hδ),mul_zero] using (hs.pow 6).mul hh

section Ops

variable {R : Type*} [NatCast R] [Add R] [Sub R] [Mul R]

def difference (f g : ℕ → R) (i : ℕ) :=
  conv (pow4 f) f (i+49) - pow4 g (i+49)

def seventh (g : ℕ → R) := conv (pow6 g) g

def finalRow (f g w p : ℕ → R) :=
  let g44 := conv (pow6 w) (conv g g)
  conv p (conv (fun i => ((2:ℕ):R)*g i-der g i) g44) 49 -
    p 0*conv (pow4 f) g44 49

end Ops

end Jet.Last

end Thirteen

end J2.ThreeNinetyOne.Eleven

module

public import J2.Seven360.Fourth.Diagonal.Linear
public import J2.Seven360.Fourth.Diagonal.Mirror

/-! # Vanishing of the nonconstant determinant in the regular exterior -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


variable {D' : Type*} [CommRing D'] {φ : K[X] → D'} {κ : K →+* D'}
    {p q r s u v : D'}

variable {ψ : K[X] → D'}

theorem similar_rank (h : Rule φ κ A 1 p) (g : Rule ψ κ B 1 p) (hn : p^12 = 0)
    (hb : X^6 ∣ A-B) :
    (φ (A^4)+ψ (B^4))*(φ (A^2)+ψ (B^2)) = (φ (A^3)+ψ (B^3))^2 := by
  obtain ⟨r,s,⟨u,hu⟩,hr,hs⟩ := h.similar g hn hb hb
  have he : (r-s)^2 = 0 := by rw [hu,mul_pow,← pow_mul,hn,zero_mul]
  rw [show A^4 = A*(A*A^2) by ring,show B^4 = B*(B*B^2) by ring,
    pow_succ' A 2,pow_succ' B 2,hr,hs,hr,hs]
  linear_combination φ (A^2)*ψ (B^2)*he

def observe (A B D : K[X]) (k : ℕ) :=
  diag 1 12 A B (A^k) + diag 1 12 (A+X^6) D ((A+X^6)^k)

theorem measured (A B D : K[X]) :
    observe A B D 4*observe A B D 2 = (observe A B D 3)^2 := by
  have d (U V : K[X]) : Rule (diag 1 12 U V) ((drop 12).comp C) U 1 (drop 12 X) :=
    ⟨diag_add U V,fun a H => diag_mul U V H a,fun H => diag_step _ _ _ (by decide)⟩
  exact similar_rank (d A B) (d _ D) (nil X 12) (by simp)

theorem regular {N H L : K[X]} {Y : Tr K 12}
    (h₀ : N.natDegree ≤ 1) (h₁ : H.natDegree ≤ 6) (h₂ : L.natDegree ≤ 11)
    (hn : drop 12 (reflect 1 N) = Y^3*observe A B D 4)
    (hh : drop 12 (reflect 6 H) = Y^5*observe A B D 3)
    (hl : drop 12 (reflect 11 L) = Y^7*observe A B D 2) :
    (N*L-H^2).natDegree ≤ 0 := by
  apply constant_mirror (i := 0) (n := 12) (m := 12) (by compute_degree;omega) _ (by decide)
  rw [sq H,reflect_sub,show 12 = 1+11 from rfl,reflect_mul _ _ h₀ h₂,
    show 1+11 = 6+6 from rfl,reflect_mul _ _ h₁ h₁,map_sub,map_mul,map_mul,hn,hh,hl]
  linear_combination Y^10*(measured A B D)

end Diagonal

end Fourth

end J2.Seven360

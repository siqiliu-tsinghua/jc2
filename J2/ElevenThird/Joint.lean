module

public import J2.ElevenThird.Source

/-! # The quadratic and cubic constraints share the same normalized vector fields -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


theorem joint [CharZero K] (h : Angle A B κ)
    (hp : X ∣ p) (hq : X^2 ∣ q) (ht : X ∣ T) (hL : X ∣ L)
    (hd : p.natDegree ≤ 12) (hn : p.coeff 12 ≠ 0)
    (hl : Variation 7 A B p q) (hs : Second A B p q S T) (hh : Third A B p q S T R L)
    (he : shear₂ A p S F c d) (hg : shear₃ A p S R G c d)
    (hw : (3*A*F-(p+C c*derivative A)^2).natDegree ≤ 16)
    (hx : (27*A^2*G-9*A*delta A p c*F+2*delta A p c^3).natDegree ≤ 24) :
    ∃ N Z H, Flow A p N Z H c d ∧ Condition A p N H c d := by
  obtain ⟨U,V,hu,hv,h₁,h₂⟩ := h.first hp hq hl
  obtain ⟨W,hw'⟩ := h.second hs hl hu hq ht h₁ h₂
  obtain ⟨I,hi,ht'⟩ := primitive h hu h₁ h₂ hq ht hL hl hs hh
  obtain ⟨r,Z,hZ⟩ := h.flow_given hu hv h₁ hw' hd hn he hw
  exact ⟨_,Z,_,hZ,condition_of_width hv hw' he hg hi ht' hx r⟩

end J2.ElevenThird

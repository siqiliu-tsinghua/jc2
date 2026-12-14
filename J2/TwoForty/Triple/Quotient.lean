module

public import J2.Moment.Extension
public import J2.Coefficients.Leading

/-! # Polynomial parts of the two fractions along the cubic of centers -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue Moment

variable {K : Type*} [Field K] {P Q G : Plane K}

/-- Four consecutive polynomial weights at each of the two exponents. -/
structure Tests (P Q G : Plane K) : Prop where
  a₀ : Quiet P Q 36 15
  a₁ : Quiet P (G*Q) 36 19
  a₂ : Quiet P (G*(G*Q)) 36 22
  a₃ : Quiet P (G*(G*(G*Q))) 36 24
  b₀ : Quiet (P^2) (Q^2) 72 27
  b₁ : Quiet (P^2) (G*Q^2) 72 30
  b₂ : Quiet (P^2) (G*(G*Q^2)) 72 34
  b₃ : Quiet (P^2) (G*(G*(G*Q^2))) 72 36

structure Fractions (P Q G R S : Plane K) (c d e : K) : Prop where
  first : Bound ordinary R 12
  second : Bound ordinary S 24
  linear : x K^24 ∣ G*Q-P*(G*R+C c*x K^15)
  square : x K^36 ∣ G*(G*Q^2)-P^2*(G*(G*S+C d*x K^27)+C e*x K^30)

theorem Tests.clear (h : Tests P Q G) (hp : MonicY P 36) (hb : Bound ordinary P 36)
    (hq : Bound ordinary Q 48) (hg : Bound ordinary G 3) (hn : border G ≠ 0) :
    ∃ R S c d e, Fractions P Q G R S c d e := by
  have hm : 0 < 36 := by decide
  have h₁ : Bound ordinary (G*Q) 51 := (hg.mul hq).mono (by decide)
  obtain ⟨R,hR⟩ := h.a₀.approx hp hm hb hq (d := 12) rfl
  obtain ⟨c,hc⟩ := hR.correct (n := 3) hg hp hm hb hq h.a₁ rfl (by decide)
  have hc' := hc.improve (n := 3) hg hn hp hm hb h₁ h.a₂ (by decide) (by decide)
  have hc'' := hc'.improve (n := 6) (G := G*G) (hg.mul hg) (by rw [map_mul];exact mul_ne_zero hn hn)
    hp hm hb h₁ (by rw [mul_assoc];exact h.a₃) (by decide) (by decide)
  have hp' : MonicY (P^2) 72 := hp.pow 2
  have hm' : 0 < 72 := by decide
  have hb' : Bound ordinary (P^2) 72 := (hb.pow 2).mono (by decide)
  have hq' : Bound ordinary (Q^2) 96 := (hq.pow 2).mono (by decide)
  have h₂ : Bound ordinary (G*Q^2) 99 := (hg.mul hq').mono (by decide)
  have h₃ : Bound ordinary (G*(G*Q^2)) 102 := (hg.mul h₂).mono (by decide)
  obtain ⟨S,hS⟩ := h.b₀.approx hp' hm' hb' hq' (d := 24) rfl
  obtain ⟨d,hd⟩ := hS.correct (n := 3) hg hp' hm' hb' hq' h.b₁ rfl (by decide)
  obtain ⟨e,he⟩ := hd.correct (n := 3) hg hp' hm' hb' h₂ h.b₂ rfl (by decide)
  have he' := he.improve (n := 3) hg hn hp' hm' hb' h₃ h.b₃ (by decide) (by decide)
  exact ⟨R,S,c,d,e,hR.degree,hS.degree,hc''.error,he'.error⟩

end J2.TwoForty.First

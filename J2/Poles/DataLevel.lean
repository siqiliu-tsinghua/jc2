module

public import J2.Poles.Unit
public import J2.Poles.Face

/-! # Reduction of a full column to an integral exterior level -/

@[expose] public section
noncomputable section
namespace J2.Poles.Data
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : Polynomial K} {J : K} {r s B D c γ l : ℕ}

/-- Reduce a full column to the integral level D/B without changing its
border or the normalized source. -/
theorem reduce_level (h : Data r s D c B γ P Q R f J) (hl : 0 < l) (hγ : l ≤ γ)
    (he : B*l = D) (hc : l < c)
    (ht : 0 < f.rootMultiplicity 0) (hz : f.rootMultiplicity 0 < B)
    (step : ∀ u : ℕ, (↑(r*D:ℕ):ℤ) ∣ (↑(s*D:ℕ):ℤ)*u →
      (↑(r*D:ℕ):ℤ) ∣ (c:ℤ)*u → r*B ∣ u) :
    ∃ U V S, Data r s D c B l U V S f J := by
  have hr := h.left
  have h₁ : 0 < r := by omega
  have hm := Nat.mul_pos h₁ (by omega : 0 < B)
  have hn := h.monic.ne_zero
  have hd : (f^r).natDegree = r*B := by rw [natDegree_pow,h.degree]
  have hu : Upper (r*B) (s*B) l c P Q (f^r) (f^s) J := by
    refine ⟨h.first,h.second,pow_ne_zero _ hn,pow_ne_zero _ hn,hm,hl,hd,?_,hc,?_,?_,h.jn,?_⟩
    · intro z hh
      rw [hd,order_pow hn] at hh
      have hz' := Nat.mul_left_cancel h₁ hh
      obtain ⟨a,ha,ha'⟩ := full_multiplicity hn h.degree hz'
      have hh' := (rootMultiplicity_pos hn).mp ht
      have hnz : z ≠ 0 := fun e => by rw [e] at hz'; omega
      simp [IsRoot,ha',ha,hnz] at hh'
    · rw [← add_mul,mul_assoc,he]; exact h.bound
    · rw [mul_assoc,mul_assoc s,he]; exact step
    · rw [← add_mul,mul_assoc (r+s),mul_assoc r,mul_assoc s,he]; exact h.equation
  obtain ⟨U,V,g,_,_,hp,hq⟩ := hu.lower hγ h.table.first
    (w := axis 1) (by simp [axis]) h.table.monic.bound
    (h.table.second.axis_of_level (by omega))
  have hU : MonicY U (r*B) :=
    ⟨hp.axis_of_level (by simpa using hl),Double.monic_slice hp g.first h.monic h.degree⟩
  obtain ⟨S,hS⟩ := Residue.table hU hm hl hp (n := s*B) hq
  have hj := g.equation
  rw [← add_mul,mul_assoc (r+s),mul_assoc r,mul_assoc s,he] at hj
  exact ⟨U,V,S,h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    g.first,g.second,h.jn,hj,hS⟩

end J2.Poles.Data

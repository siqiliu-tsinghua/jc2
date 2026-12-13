module

public import J2.Poles.Outer
public import J2.Double.Normalize

/-! # Full columns of height D. Clearing the slopes above the diagonal -/

@[expose] public section
noncomputable section
namespace J2.Poles.Data
open Residue Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : Polynomial K} {J : K} {r s D c γ : ℕ}

theorem unit (h : Data r s D c D γ P Q R f J) (hγ : 1 ≤ γ) (hc : 1 < c)
    (ht : 0 < f.rootMultiplicity 0) (hz : f.rootMultiplicity 0 < D)
    (step : ∀ u : ℕ, (↑(r*D:ℕ):ℤ) ∣ (↑(s*D:ℕ):ℤ)*u →
      (↑(r*D:ℕ):ℤ) ∣ (c:ℤ)*u → r*D ∣ u) :
    ∃ U V S, Data r s D c D 1 U V S f J := by
  have hr := h.left
  have h₁ : 0 < r := by omega
  have hm := Nat.mul_pos h₁ h.dp
  have hn := h.monic.ne_zero
  have hd : (f^r).natDegree = r*D := by rw [natDegree_pow,h.degree]
  have he : (r*D+s*D)*1 = (r+s)*D := by rw [mul_one,add_mul]
  have hu : Upper (r*D) (s*D) 1 c P Q (f^r) (f^s) J := by
    refine ⟨h.first,h.second,pow_ne_zero _ hn,pow_ne_zero _ hn,hm,by decide,hd,?_,
      hc,by rw [he]; exact h.bound,by simpa only [mul_one] using step,h.jn,?_⟩
    · intro z hh
      rw [hd,order_pow hn] at hh
      have hz' := Nat.mul_left_cancel h₁ hh
      have hfull := full_multiplicity hn h.degree hz'
      obtain ⟨a,ha,ha'⟩ := hfull
      have hh' := (rootMultiplicity_pos hn).mp ht
      have hnz : z ≠ 0 := fun e => by rw [e] at hz'; omega
      simp [IsRoot,ha',ha,hnz] at hh'
    · rw [he,mul_one,mul_one]; exact h.equation
  obtain ⟨U,V,g,_,_,hp,hq⟩ := hu.lower hγ h.table.first
    (w := axis 1) (by simp [axis]) h.table.monic.bound
    (h.table.second.axis_of_level (by omega))
  have hU : MonicY U (r*D) :=
    ⟨hp.axis_of_level (by decide), Double.monic_slice hp g.first h.monic h.degree⟩
  obtain ⟨S,hS⟩ := Residue.table hU hm (by decide : 0 < 1) hp (n := s*D) hq
  exact ⟨U,V,S,h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,g.first,g.second,
    h.jn,by simpa only [he,mul_one,← add_mul] using g.equation,hS⟩

end J2.Poles.Data

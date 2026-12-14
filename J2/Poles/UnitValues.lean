module

public import J2.Poles.Unit

/-! # Integral exterior reduction retaining every centered coefficient -/

@[expose] public section
noncomputable section
namespace J2.Poles.Data
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R U V : Plane K}
    {f : Polynomial K} {J : K} {r s D c γ : ℕ}

def Preserves (P Q U V : Plane K) : Prop :=
  ∀ (z : K) (m N i : ℕ) (w : K), 0 < m →
    Value (center z P) (center z Q) m N i w → Value (center z U) (center z V) m N i w

theorem Preserves.shift {a : ℕ} (h : Preserves P Q U V) (ha : 0 < a) (t : K) :
    Preserves P Q (subst (x K) (shiftY a t) U) (subst (x K) (shiftY a t) V) := by
  intro z m N i w hm hv
  simpa only [center,shiftY,subst_subst,subst_x,subst_y,subst_C,map_add,map_mul,map_pow,
    add_right_comm] using (h z m N i w hm hv).shift hm ha t

variable [CharZero K] [IsAlgClosed K]

theorem unit_values (h : Data r s D c D γ P Q R f J) (hγ : 1 ≤ γ) (hc : 1 < c)
    (ht : 0 < f.rootMultiplicity 0) (hz : f.rootMultiplicity 0 < D)
    (step : ∀ u : ℕ, (↑(r*D:ℕ):ℤ) ∣ (↑(s*D:ℕ):ℤ)*u →
      (↑(r*D:ℕ):ℤ) ∣ (c:ℤ)*u → r*D ∣ u) :
    ∃ U V S, Data r s D c D 1 U V S f J ∧ Preserves P Q U V := by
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
  obtain ⟨U,V,hs,g,_,_,hp,hq⟩ := hu.lower_preserving (Preserves P Q)
    (fun z hi g => g.shift (by omega) z) (fun _ _ _ _ _ _ h => h) hγ h.table.first
    (w := axis 1) (by simp [axis]) h.table.monic.bound
    (h.table.second.axis_of_level (by omega))
  have hU : MonicY U (r*D) :=
    ⟨hp.axis_of_level (by decide), Double.monic_slice hp g.first h.monic h.degree⟩
  obtain ⟨S,hS⟩ := Residue.table hU hm (by decide : 0 < 1) hp (n := s*D) hq
  exact ⟨U,V,S,⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,g.first,g.second,
    h.jn,by simpa only [he,mul_one,← add_mul] using g.equation,hS⟩,hs⟩

end J2.Poles.Data

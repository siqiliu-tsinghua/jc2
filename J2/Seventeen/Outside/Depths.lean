module

public import J2.Seventeen.Outside.Early

/-! # Checked separation depths for the remaining clusters -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {a b i j k γ : ℕ} {w : Weight}

variable {E c u v step : ℕ}

def checkDepth (step E c k d : ℕ) (exception : Bool) : Bool :=
  (List.range (k/step+1)).all fun v => (List.range v).all fun u => (List.range (k/step+1)).all fun l =>
    decide (0 < u → d*u < v → u.Coprime v → u*k < v*E → step*v ≤ k →
      0 < step*l → step*l < k → step*v+step*l ≤ k ∨ v*(step*l) ≤ k →
      v*E-u*k ∣ (v*c+u)*(step*l) → exception = true ∧ u = 2 ∧ v = 3)

theorem Early.check {d : ℕ} {flag : Bool} (h : Early E c k u v step)
    (hd : d*u < v) (ht : checkDepth step E c k d flag = true) :
    flag = true ∧ u = 2 ∧ v = 3 := by
  obtain ⟨l,hl,hl',⟨s,rfl⟩,hm,hh⟩ := h.pole
  have hs : 0 < step := Nat.pos_of_dvd_of_pos ⟨s,rfl⟩ hl
  have hv := (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; exact h.size : v*step ≤ k)
  have ht' := (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; exact hl'.le : s*step ≤ k)
  simp only [checkDepth,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  exact ht v (by omega) u h.below s (by omega) h.pos hd h.cop h.height h.size hl hl' hm hh

namespace Cluster
variable [CharZero K] [IsAlgClosed K]

theorem safe {d : ℕ} (h : Cluster P E c k step) (hd : 0 < d)
    (hr : k ≤ d*E) (ht : checkDepth step E c k d false = true) :
    Bound (inward 1 d) P (-(k:ℤ)) := by
  rcases h.at_depth hd hr with hx|⟨u,v,hv,he,_⟩
  · simpa using hx
  have := (hv.check he ht).1
  contradiction

theorem main (h : Cluster P 30 1 30) :
    Bound (inward 1 1) P (-30) ∨
      (Bound (inward 2 3) P (-60) ∧
       ∀ w : K, (border (reindex (inward 2 3) (-60) 1 P)).rootMultiplicity w ≠ 30) := by
  rcases h.at_depth (by decide : 0 < 1) (by decide) with hx|⟨u,v,hv,he,hp,hw⟩
  · exact Or.inl hx
  obtain ⟨_,rfl,rfl⟩ := hv.check he (flag := true) (by decide +kernel)
  exact Or.inr ⟨hp,hw⟩

theorem outer (h : Cluster P 30 1 12) : Bound (inward 1 1) P (-12) :=
  h.safe (d := 1) (by decide) (by decide) (by decide +kernel)

theorem twin (h : Cluster P 18 3 18) : Bound (inward 1 1) P (-18) :=
  h.safe (d := 1) (by decide) (by decide) (by decide +kernel)

theorem large (h : Cluster P 48 4 24) : Bound (inward 1 1) P (-24) :=
  h.safe (d := 1) (by decide) (by decide) (by decide +kernel)

theorem half₁ (h : Cluster P 18 3 24) : Bound (inward 1 3) P (-24) :=
  h.safe (d := 3) (by decide) (by decide) (by decide +kernel)

theorem half₂ (h : Cluster P 18 3 30) : Bound (inward 1 3) P (-30) :=
  h.safe (d := 3) (by decide) (by decide) (by decide +kernel)

end Cluster

end J2.Seventeen

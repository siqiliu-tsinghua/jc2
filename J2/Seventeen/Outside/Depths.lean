module

public import J2.Seventeen.Outside.Early

/-! # Checked separation depths for the remaining clusters -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {a b i j k γ : ℕ} {w : Weight}

variable {E c u v : ℕ}

def checkDepth (E c k d : ℕ) (exception : Bool) : Bool :=
  (List.range 6).all fun v => (List.range v).all fun u => (List.range 5).all fun l =>
    decide (0 < u → d*u < v → u.Coprime v → u*k < v*E → 6*v ≤ k →
      0 < 6*l → 6*l < k → 6*v+6*l ≤ k ∨ v*(6*l) ≤ k →
      v*E-u*k ∣ (v*c+u)*(6*l) → exception = true ∧ u = 2 ∧ v = 3)

theorem Early.check {d : ℕ} {flag : Bool} (h : Early E c k u v)
    (hk : k ≤ 30) (hd : d*u < v) (ht : checkDepth E c k d flag = true) :
    flag = true ∧ u = 2 ∧ v = 3 := by
  obtain ⟨l,hl,hl',⟨s,rfl⟩,hm,hh⟩ := h.pole
  have hv := h.size
  simp only [checkDepth,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  exact ht v (by omega) u h.below s (by omega) h.pos hd h.cop h.height hv hl hl' hm hh

namespace Cluster
variable [CharZero K] [IsAlgClosed K]

theorem safe {d : ℕ} (h : Cluster P E c k) (hk : k ≤ 30) (hd : 0 < d)
    (hr : k ≤ d*E) (ht : checkDepth E c k d false = true) :
    Bound (inward 1 d) P (-(k:ℤ)) := by
  rcases h.at_depth hd hr with hx|⟨u,v,hv,he,_⟩
  · simpa using hx
  have := (hv.check hk he ht).1
  contradiction

theorem main (h : Cluster P 30 1 30) :
    Bound (inward 1 1) P (-30) ∨
      (Bound (inward 2 3) P (-60) ∧
       ∀ w : K, (border (reindex (inward 2 3) (-60) 1 P)).rootMultiplicity w ≠ 30) := by
  rcases h.at_depth (by decide : 0 < 1) (by decide) with hx|⟨u,v,hv,he,hp,hw⟩
  · exact Or.inl hx
  obtain ⟨_,rfl,rfl⟩ := hv.check (by decide) he (flag := true) (by decide +kernel)
  exact Or.inr ⟨hp,hw⟩

theorem outer (h : Cluster P 30 1 12) : Bound (inward 1 1) P (-12) :=
  h.safe (d := 1) (by decide) (by decide) (by decide) (by decide +kernel)

theorem twin (h : Cluster P 18 3 18) : Bound (inward 1 1) P (-18) :=
  h.safe (d := 1) (by decide) (by decide) (by decide) (by decide +kernel)

theorem large (h : Cluster P 48 4 24) : Bound (inward 1 1) P (-24) :=
  h.safe (d := 1) (by decide) (by decide) (by decide) (by decide +kernel)

theorem half₁ (h : Cluster P 18 3 24) : Bound (inward 1 3) P (-24) :=
  h.safe (d := 3) (by decide) (by decide) (by decide) (by decide +kernel)

theorem half₂ (h : Cluster P 18 3 30) : Bound (inward 1 3) P (-30) :=
  h.safe (d := 3) (by decide) (by decide) (by decide) (by decide +kernel)

end Cluster

end J2.Seventeen

module

public import J2.Variation.Initial

/-! # The terminal test depends only on four rows -/

@[expose] public section
noncomputable section
namespace J2.Variation
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V W R T : Plane K}
    {f g p q e h : K[X]} {a c d J z : K} {i j n m l k : ℕ}


open GD FivePairs
variable {v : Values K} {H p₀ l₀ e₀ d₀ t₀ : K}

theorem End.congr {w : Values K} {r : K} (h : End v H J r)
    (he : ∀ k ≤ 3, ∀ i, v k i = w k i) : End w H J r := by
  obtain ⟨p,e,d,t,l,hi,hr⟩ := h.first
  obtain ⟨x,a,b,c,y,hc⟩ := h.rows
  refine ⟨⟨p,e,d,t,l,⟨hi.nz,hi.scale,hi.data,hi.source,?_,?_,?_,?_⟩,hr⟩,⟨x,a,b,c,y,?_⟩⟩
  · rw [← he _ (by decide),hi.zero]
  · rw [← he _ (by decide),hi.one]
  · rw [← he _ (by decide),hi.two]
  · rw [← he _ (by decide),hi.three]
  have ha (k : ℕ) (hk : k ≤ 3) (i : ℕ) : above v k i = above w k i := by
    simp only [above,he (k-1) (by omega)]
  constructor <;> intro k hk
  · simpa only [he k hk] using hc.one k hk
  · simpa only [he k hk,ha k hk] using hc.two k hk
  simpa only [he k hk,ha k hk] using hc.three k hk

/-- Entries to the left of the diagonal vanish before the rescaling. -/
theorem vanish (hp : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) P (-((↑(1:ℕ):ℤ)*↑(12:ℕ))))
    (hi : i < baseDegree k) : (coeffX P k).coeff i = 0 := by
  rw [coeffX_coeff,entry]
  by_contra hn
  have he := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at he
  norm_num at he
  unfold baseDegree at hi
  omega

end J2.Variation

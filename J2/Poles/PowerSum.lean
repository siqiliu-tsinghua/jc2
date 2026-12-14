module

public import J2.Poles.Gather
public import J2.Residue.Two

/-! # Sums of selected poles for arbitrary positive numerator powers -/

@[expose] public section
noncomputable section
namespace J2.Poles.Data
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : Polynomial K} {xs : List K}
    {r s D c B γ i j N p k G H : ℕ}

/-- Take the same list of contributing centres for several powers.
Other roots satisfy the strict pole inequality and need not be ordered. -/
theorem power_sum (h : Data r s D c B γ P Q R f J)
    (hγ : 0 < γ) (h₀ : 0 < f.rootMultiplicity 0) (hk : 0 < k)
    (hn : (0::xs).Nodup) (hx : ∀ z ∈ xs, f.rootMultiplicity z = k)
    (he : r*D+G = r*B*γ) (hf : s*D+H = s*B*γ)
    (hg : ((γ:ℤ)-c)*(r*B:ℕ) ≤ G) (hi : i+j+(r*B-1)*γ = s*B*p*γ)
    (ht : ((G:ℤ)+j-↑(H*p:ℕ))*(r*B:ℕ) < G) (hN : i+2*(r*D) < N)
    (hl : ∀ z ∉ xs, 0 < f.rootMultiplicity z →
      (c:ℤ)*↑(r*f.rootMultiplicity z:ℕ) ≤ ↑(r*D:ℕ) ∧
      ((↑(r*D:ℕ):ℤ)+i-↑(s*D*p:ℕ))*↑(r*f.rootMultiplicity z:ℕ) < ↑(r*D:ℕ)) :
    ∃ w : K → K, (xs.map w).sum = 0 ∧
      ∀ z ∈ xs, Value (center z P) (center z Q ^ p) (r*k) N i (w z) := by
  have hr : 0 < r := Nat.lt_trans (by decide) h.left
  have hm : 0 < r*B := Nat.mul_pos hr (h₀.trans_le ((order_le_degree f 0).trans_eq h.degree))
  obtain ⟨U,V,t,he'⟩ := h.table.power_vanish hm hγ h.source
    (by have := h.bound; rw [add_mul] at this; omega) he hf hg hi ht N
  have hb := t.border_of_degree (by omega) (h.monic.pow r) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  obtain ⟨w,hw,hv⟩ := t.gather hb h.monic h.degree ((rootMultiplicity_pos h.monic.ne_zero).mp h₀)
    hr (by omega : i < N) hn (fun z hz => by rw [hx _ hz]; exact hk) (by
      intro z hz hs v hv
      obtain ⟨T,W,ht,hT,hh⟩ := hv
      by_contra hv
      obtain ⟨hc,hd⟩ := hl z hs hz
      exact hd.not_ge (ht.power_weight (Nat.mul_pos hr hz) hT hN (hh.trans_ne hv)
        ((h.source.power p).centered z) hc))
  exact ⟨w,hw.trans he',fun z hz => by simpa only [map_pow,hx z hz] using hv z hz⟩

end J2.Poles.Data

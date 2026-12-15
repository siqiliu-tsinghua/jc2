module

public import J2.Poles.SwapPower
public import J2.Residue.Select

/-! # Selecting a single pole of a reversed power with interchanged polynomials -/

@[expose] public section
noncomputable section
namespace J2.Poles.Data
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f : K[X]} {J z : K}
    {r s D c B γ p i j G H l k N : ℕ}

/-- Transfer a missing reversed coefficient to a unique centre. All
remaining roots need only satisfy a common upper bound on their orders. -/
theorem swap_select (h : Data r s D c B γ P Q R f J)
    (hz : f.rootMultiplicity z = k)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ l)
    (hγ : 0 < γ) (hk : 0 < k) (hb : k < B)
    (he : r*D+G = r*B*γ) (hf : s*D+H = s*B*γ)
    (hg : ((γ:ℤ)-c)*(s*B:ℕ) ≤ H) (hi : i+j+(s*B-1)*γ = r*B*p*γ)
    (ht : ((H:ℤ)+j-↑(G*p:ℕ))*(s*B:ℕ) < H)
    (hn : i+2*(s*D) < N) (hc : c*(s*l) ≤ s*D)
    (hw : ((↑(s*D:ℕ):ℤ)+i-↑(r*D*p:ℕ))*↑(s*l:ℕ) < ↑(s*D:ℕ)) :
    Value (center z Q) ((center z P)^p) (s*k) N i 0 := by
  have hs : 0 < s := (Nat.zero_le r).trans_lt h.right
  have hm := Nat.mul_pos hs (hk.trans hb)
  obtain ⟨S,t⟩ := h.swap_table hm hγ p
  have hv := h.swap_vanish t hm he hf hg hi ht
  have hu := (t.forward N).select_power
    (show (border Q).rootMultiplicity z = s*k by rw [h.second,order_pow h.monic.ne_zero,hz])
    (Nat.mul_pos hs hk) (Nat.mul_lt_mul_of_pos_left hb hs) hn (h.source.swap.power p) (by
      intro y hy _
      rw [h.second,order_pow h.monic.ne_zero]
      have hh := Nat.mul_le_mul_left s (hl y hy)
      refine ⟨by exact_mod_cast (Nat.mul_le_mul_left c hh).trans hc,?_⟩
      by_cases hp : 0 ≤ (↑(s*D:ℕ):ℤ)+i-↑(r*D*p:ℕ)
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hp) hw
      exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (by positivity))
        (by exact_mod_cast Nat.mul_pos hs h.dp))
  rw [hv,map_pow] at hu
  exact hu

end J2.Poles.Data

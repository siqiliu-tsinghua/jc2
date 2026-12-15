module

public import J2.TwoSixteen.Amplitude
public import J2.Poles.LinearOrbit
public import J2.Poles.Sum
public import J2.Cluster.Normalized

/-! # The ramified splitting of the conjugate triple roots -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Polynomial Residue Cluster GD Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {L : Polynomial K}

/-- The contributions at zero and at the conjugate pair have relative
weights four, one and one, for both terminal cuts. -/
theorem halves {D c a b k N l : ℕ} (h : Chart P Q 2 3 D c 3)
    (t : Tie P Q 2 3 3 a 2) (u : Cut 2 3 D c 3 a 2 3 b) (g : Split P Q H 2 3 3 a 2)
    (ho : Orbits (unitLeading (col H)) L 2 1) (hl : masses L = [1])
    (hv : Value Q (P^3) 9 N l 0) (hc : b = 7 ∨ b = 11) (hk : b+4*k = 15)
    (hi : 4*k+a*(6*3) = 2*l+a*8) (hn : a*9+(a*(6*3)+120) ≤ 2*N) : False := by
  have hh := hv.next_power (by decide) t.ap t.bp t.first t.second (j := 4*k) (M := 120)
    hi hn
  obtain ⟨B,W,hw,he⟩ := hh
  obtain ⟨hm,hd,⟨α,ha,hp⟩,⟨β,hβ,hq⟩⟩ := g.normalized t
  have hb := hw.border_of_degree (by decide) (hm.pow 3) (by rw [natDegree_pow,hd]) hβ hq
  have hd' : L.natDegree ≤ 1 := by rw [← masses_total,hl]; decide
  obtain ⟨vs,hvs,hs,hvals⟩ := hw.sum_roots hb hm hd (ho.linear_separable hd')
    (by decide) (by decide) (by omega : 4*k < 120)
  obtain ⟨J,hJ,hj⟩ := Cluster.source h t u
  apply scaled_sum_ne (A := 16*β^2*(L.eval 0)^2) (l := vs)
    (by intro h; rw [h,List.length_nil] at hvs; contradiction)
    (mul_ne_zero (pow_ne_zero 2 ha) (div_ne_zero hJ (Nat.cast_ne_zero.mpr (by omega : 3-k ≠ 0)))) _ (hs.symm.trans he)
  intro v hv
  obtain ⟨z,hz,hv'⟩ := hvals v hv
  have hz' := ho.linear_order hd' hz
  have hz'' := (unit_order (g.col_ne t.bp) z).symm.trans hz'
  rw [map_pow] at hv'
  have h₁ := amplitude_at hc hk (h.child t u g z hz'' (by omega)) hp hq hj hJ hz' hv'
  rcases ho.linear_derivative hd' hz with hy|hy <;> rw [hy] at h₁
  · refine ⟨4,by decide,?_⟩
    norm_num
    linear_combination 4*h₁
  · refine ⟨1,by decide,?_⟩
    norm_num at h₁ ⊢
    linear_combination h₁

/-- On the 11/2 chart all three simple contributions have the same
scale. Their relative weights are four at zero and one at each other root. -/
theorem eleven_halves (h : Chart P Q 2 3 18 9 3)
    (t : Tie P Q 2 3 3 11 2) (u : Cut 2 3 18 9 3 11 2 3 7) (g : Split P Q H 2 3 3 11 2)
    (ho : Orbits (unitLeading (col H)) L 2 1) (hl : masses L = [1])
    (hv : Value Q (P^3) 9 240 59 0) : False := by
  exact halves (k := 2) h t u g ho hl hv (Or.inl rfl) (by decide) (by decide) (by decide)

end J2.TwoSixteen

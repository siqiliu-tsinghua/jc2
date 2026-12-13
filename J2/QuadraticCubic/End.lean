module

public import J2.QuadraticCubic.Leading
public import J2.Poles.Reverse
public import J2.Crossing.Direct
public import J2.Residue.Reverse

/-! # The quadratic/cubic obstruction in an ordinary diagonal chart -/

@[expose] public section
noncomputable section
namespace J2.QuadraticCubic
open Polynomial

variable {K : Type*} [Field K] {P Q T : Plane K} {n k i : ℕ} {f : Polynomial K} {J p z : K}

theorem upper (hp : Bound (dir 1 1) P n) (hl : Bound (inward 1 1) P (-↑k))
    (he : n = k+i) : Bound (axis 0) (reindex (dir 1 1) n 1 P) i := by
  intro d hd
  have hh := hp.reverse_slope hl d hd
  rw [wt_dir] at hh
  rw [wt_axis]
  omega

variable [CharZero K] [IsAlgClosed K]

theorem impossible (h : Bound (dir 1 1) P (↑(k*2+2:ℕ)))
    (ht : T = reindex (dir 1 1) (↑(k*2+2:ℕ)) 1 P)
    (hl : Bound (axis 0) T 2) (hq : Bound (axis 0) Q 3)
    (hp : p ≠ 0) (he : border P = C p*f^2) (hf : f ≠ 0)
    (hk : f.rootMultiplicity 0 = k) (hd : f.natDegree = k+1) (hn : 0 < k)
    (hj : J ≠ 0) (hj' : jac T Q = MvPolynomial.C J*x K^4) : False := by
  obtain ⟨a,d,ha,hb,h₀,h₁,h₂⟩ := square hf hk hd
  have hi : Bound (dir 1 1) T (↑(k*2+2:ℕ)) := ht ▸ h.invert_level
  have h₃ : entry T 2 (k*2) = p*a^2 := by
    rw [ht,h.reverse_edge (by omega),he,coeff_C_mul,h₀]
  have h₄ : entry T 1 (k*2+1) = p*(2*a*d) := by
    rw [ht,h.reverse_edge (by omega),he,coeff_C_mul,h₁]
  have h₅ : entry T 0 (k*2+2) = p*d^2 := by
    rw [ht,h.reverse_edge (by omega),he,coeff_C_mul,h₂]
  have hA := diagonal hi (by omega) (h₃.trans_ne (mul_ne_zero hp (pow_ne_zero 2 ha)))
  have hD := diagonal hi (by omega) (h₄.trans_ne (mul_ne_zero hp
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)))
  have hF := diagonal hi (by omega) (h₅.trans_ne (mul_ne_zero hp (pow_ne_zero 2 hb)))
  rw [coeffX_zero] at hF
  exact (rows hl hq hj hj').no_square (by omega) hA hD hF hp ha hb
    (by rwa [coeffX_coeff]) (by rwa [coeffX_coeff]) (by rwa [border_coeff])

theorem no_child : Sieve.children 2 3 7 6 6 (Sieve.survives 2 3 6) = false := by decide +kernel

set_option maxHeartbeats 800000 in
theorem exclude98 (h : Branch P Q T z 49 2 3 42 7 7 1 7 6 6) : False := by
  obtain ⟨U,V,p,q,J,hp,_,h',t,hU⟩ := h.direct rfl (by decide) (by decide)
    (by decide : Nat.Coprime 1 1) (by decide) no_child
    (by norm_num; intro r h₁ h₂; omega)
  obtain ⟨W,Z,hw,hl,hl',hw',hz⟩ := h'.lower (by decide) hU
    (by intro n hn; rw [inward_zero,inward_one]; omega) t.first t.second
  obtain ⟨hf,hd,hk,_⟩ := h.moved
  have he : ordinary = dir 1 1 := by funext d; simp [dir,ordinary]
  rw [he] at hw' hz
  have h₁ := upper hw' hl (i := 2) (by decide)
  have h₂ := upper hz hl' (i := 3) (by decide)
  exact impossible (k := 6) hw' rfl h₁ h₂ hp hw.first hf hk hd (by decide) hw.jn
    (reverse_source hw' hz hw.equation (by decide))

end J2.QuadraticCubic

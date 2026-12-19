module

public import J2.ThreeEightyFour.TriadCubic

/-! # Interpolation and bounds for the common cubic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

structure Chart (b u : K) (f g : K[X]) (p q : Place K) : Prop where
  small : f.natDegree ≤ 2
  linear : g.natDegree ≤ 1
  atL : p.a = 0
  atR : q.a = b
  left : Anchor p b (-b) u g
  right : Anchor q b b u g

variable {p q : Place K}

theorem Rows.chart (h : Rows P b c f) (hp : Pair P Q b) :
    ∃ (u : K) (g : K[X]) (p q : Place K), Chart b u f g p q ∧ Corner P p ∧ Corner P q := by
  obtain ⟨p,q,ha,hb,hp',hq'⟩ := hp.corners
  obtain ⟨u,hu,hv⟩ := h.common hp ha hb hp' hq'
  let x₀ := (-b)^8*p.z^3
  let x₁ := b^8*q.z^3
  let g := C x₀ + C ((x₁-x₀)/b)*X
  refine ⟨u,g,p,q,⟨h.low,?_,ha,hb,⟨by rw [ha]; exact Root.left _,neg_ne_zero.mpr hp.bn,
    hp'.zn,hu,?_⟩,⟨by rw [hb]; exact Root.right _,hp.bn,hq'.zn,hv,?_⟩⟩,hp',hq'⟩
  · exact natDegree_add_le_of_degree_le (by simp)
      ((natDegree_mul_le).trans (by simp))
  · simp [g,ha,x₀]
  · simp [g,hb,div_mul_cancel₀ _ hp.bn,x₁]

omit [CharZero K] [IsAlgClosed K]
theorem Anchor.nonzero (h : Anchor p b d u g) : g.eval p.a ≠ 0 := by
  rw [h.value]
  exact mul_ne_zero (pow_ne_zero _ h.dn) (pow_ne_zero _ h.zn)

theorem Chart.bn (h : Chart b u f g p q) : b ≠ 0 := h.right.dn

theorem Chart.eval_L (h : Chart b u f g p q) : g.eval 0 ≠ 0 := h.atL ▸ h.left.nonzero
theorem Chart.eval_R (h : Chart b u f g p q) : g.eval b ≠ 0 := h.atR ▸ h.right.nonzero

theorem cubic_bound (b u : K) (f g : K[X]) :
    Bound (axis 1) (cubic b u f g) 3 := by
  have hh := W_bound b f
  exact ((((along_bound _).pow 2).mul (hh.pow 3)).add
    ((((along_bound _).C_mul _).mul hh).mono (by decide))).sub
      ((along_bound _).mono (by decide))

theorem cubic_top (b u : K) (f g : K[X]) :
    slice (cubic b u f g) 3 = base b^8 := by
  have h : Bound (axis 1) (W b f) (↑(1:ℕ)) := W_bound _ _
  rw [cubic,← map_pow,slice_sub,slice_add,slice_along_mul,mul_assoc (MvPolynomial.C u),slice_scale,slice_along_mul,
    slice_along,h.slice_zero (j := 3) (by decide),show slice (W b f^3) 3 = _ from
      h.slice_pow 3,W_top]
  simp [← pow_mul,← pow_add]

theorem Chart.infinity (h : Chart b u f g p q) :
    Infinity (correction b f) (cubic b u f g) 1 := by
  have hd : Infinity (correction b f) (along (base b)) 2 :=
    Infinity.basic _ (along_degree (base_degree b).le _)
  have hw := W_infinity b h.small
  have ht : Infinity (correction b f) (MvPolynomial.C u) 0 :=
    Infinity.basic _ (bound_C _ _)
  exact (((hd.pow 2).mul (hw.pow 3)).add ((ht.mul hd).mul hw)).sub
    (Infinity.basic _ (along_degree h.linear _))

end J2.ThreeEightyFour.Triad

module

public import J2.RationalMinors.Powered
public import J2.Minors.Weights

/-! # Directional order estimates for rational moment determinants -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

def cost (I J : Fin h → ℕ) : ℤ := h+((∑ i, (I i:ℤ))+(∑ j, (J j:ℤ)))

theorem cost_val (h : ℕ) : cost (Fin.val : Fin h → ℕ) Fin.val = (h:ℤ)*h := by
  unfold cost
  have he : (∑ i : Fin h, (i.rev.val:ℤ)) = ∑ i : Fin h, (i.val:ℤ) :=
    Equiv.sum_comp (Fin.revPerm (n := h)) (fun i => (i.val:ℤ))
  have hh : (∑ i : Fin h, ((i.rev.val:ℤ)+i.val)) = ∑ _i : Fin h, ((h:ℤ)-1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_rev]
    omega
  rw [Finset.sum_add_distrib,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [hh]
  ring

namespace Rows
variable (t₀ : Rows P Q m d A M)
include t₀

theorem chart (hm : 0 < m) (hp : Bound (dir a b) P r) (hq : Bound (dir a b) Q s)
    (hI : ∀ i, I i ≤ d) (hJ : ∀ j, J j ≤ d) :
    ∃ t A' L, Rows (reindex (dir a b) r 1 P) (reindex (dir a b) s 1 Q) m d A' L ∧
      Change a b t (A*slice P m) (A'*slice (reindex (dir a b) r 1 P) m) ∧
      Change a b (h*(t+s-r)+cost I J*b) (block M I J).det (block L I J).det := by
  obtain ⟨t,A',L,ht,hd,he⟩ := t₀.change hm hp hq
  refine ⟨t,A',L,ht,hd,?_⟩
  unfold cost
  rw [add_mul (h:ℤ),← add_assoc,← mul_add]
  exact Change.minor he hI hJ

theorem estimate_mixed [CharZero K] [IsAlgClosed K] (hj : Mixed P Q) (hy : Bound (axis 1) P m)
    (hm : 0 < m) (hp : Bound (dir a b) P E) (ha : a ≠ 0) (hc : (b+a)*m ≤ E)
    (he : (k:ℤ)*a+m*b = E) (hk : (slice P m).coeff k ≠ 0)
    (hD : (A*slice P m).coeff j ≠ 0)
    (hle : ∀ l, (A*slice P m).coeff l ≠ 0 → (l:ℤ)*a ≤ j*a)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (hi : (block M I J).det.coeff i ≠ 0) :
    (h:ℤ)*h*E ≤ (cost I J*b+a*(h*j-(i:ℤ)))*m := by
  obtain ⟨F,hq,hs⟩ := hj.chart hp he hk
  obtain ⟨t,A',L,t',hd,hh⟩ := t₀.chart hm hp hq hI hJ
  obtain ⟨hn,hd'⟩ := hd.trailing ha hD hle
  obtain ⟨i',hi',hu⟩ := hh.hit ha hi
  have hv := t'.order_packet (reindex_y _ hy) hm (hp.dir_top ha he hk) hn
    hs hc hI hJ hu
  linear_combination hv + (m:ℤ)*hi' - (m:ℤ)*h*hd'

theorem estimate_powered [CharZero K] [IsAlgClosed K] (hj : Powered P Q) (hy : Bound (axis 1) P m)
    (hm : 0 < m) (hp : Bound (dir a b) P E) (ha : a ≠ 0) (hc : (b+a)*m ≤ E)
    (he : (k:ℤ)*a+m*b = E) (hk : (slice P m).coeff k ≠ 0)
    (hD : (A*slice P m).coeff j ≠ 0)
    (hle : ∀ l, (A*slice P m).coeff l ≠ 0 → (l:ℤ)*a ≤ j*a)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (hi : (block M I J).det.coeff i ≠ 0) :
    (h:ℤ)*h*E ≤ (cost I J*b+a*(h*j-(i:ℤ)))*m :=
  t₀.estimate_mixed hj.mixed hy hm hp ha hc he hk hD hle hI hJ hi

theorem estimate [CharZero K] [IsAlgClosed K] (hj : Keller P Q) (hy : Bound (axis 1) P m)
    (hm : 0 < m) (hp : Bound (dir a b) P E) (ha : a ≠ 0) (hc : (b+a)*m ≤ E)
    (he : (k:ℤ)*a+m*b = E) (hk : (slice P m).coeff k ≠ 0)
    (hD : (A*slice P m).coeff j ≠ 0)
    (hle : ∀ l, (A*slice P m).coeff l ≠ 0 → (l:ℤ)*a ≤ j*a)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (hi : (block M I J).det.coeff i ≠ 0) :
    (h:ℤ)*h*E ≤ (cost I J*b+a*(h*j-(i:ℤ)))*m :=
  t₀.estimate_powered (linear hj) hy hm hp ha hc he hk hD hle hI hJ hi

end Rows

end J2.RationalMinors

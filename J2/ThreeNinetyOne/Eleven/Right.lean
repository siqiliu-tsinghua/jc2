module

public import J2.ThreeNinetyOne.Eleven.Support
public import J2.Local.Beyond
import J2.Approx.Nonzero

/-! # Exterior orders down to the terminal weight -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V : Plane K} {z β J δ a : K} {l n : ℕ} {w : Weight}

/-- A guide in the reverse order also gives an upper bound at equality. -/
structure Right (P Q : Plane K) : Prop where
  pn : P ≠ 0
  qn : Q ≠ 0
  guide : WideGuides Q 30 P 24 24
  orders : ∀ ⦃v : Weight⦄ ⦃A : ℤ⦄, 0 < v 0 → v 0*24 < A → Top v P A →
    ∀ a : K, 24 ∣ (faceCol v A P).rootMultiplicity a

theorem right_of_order {f : K[X]} (h : Data 4 5 6 5 12 7 P Q R f J)
    (ho : f.rootMultiplicity a = 11) : Right P Q := by
  have ht : Tall P 24 5 (f^4) := by
    refine ⟨by decide,by decide,layer_border h.first (h.monic.pow 4).ne_zero _,
      not_full_of_order (h.monic.pow 4).ne_zero (z := a) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero,ho]; decide
    · rw [order_pow h.monic.ne_zero,ho,natDegree_pow,h.degree]; decide
    · rw [natDegree_pow,h.degree]; decide
  have hu : Tall Q 30 5 (f^5) := by
    refine ⟨by decide,by decide,layer_border h.second (h.monic.pow 5).ne_zero _,
      not_full_of_order (h.monic.pow 5).ne_zero (z := a) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero,ho]; decide
    · rw [order_pow h.monic.ne_zero,ho,natDegree_pow,h.degree]; decide
    · rw [natDegree_pow,h.degree]; decide
  have he : localJac 30 24 Q P = MvPolynomial.C (-J)*x K^49 := by
    rw [localJac_swap,show localJac 24 30 P Q = MvPolynomial.C J*x K^49 from h.equation,
      map_neg,neg_mul]
  refine ⟨ht.first.top.nonzero,hu.first.top.nonzero,
    (hu.right_outer ht.first (neg_ne_zero.mpr h.jn) (by decide) he).1,?_⟩
  intro v A hx ha hp z
  have hh := ((ht.right_outer hu.first h.jn (by decide) h.equation).2 hx ha hp z).2
  omega

theorem Input.right (h : Input P Q R β J) : Right P Q :=
  right_of_order h.data (order h.nz)

theorem Input.right_center (h : Input P Q R β J) (a : K) :
    Right (center a P) (center a Q) := by
  apply right_of_order (a := -a) (h.data.translate a)
  rw [order_comp h.data.monic.ne_zero (by simp),eval_add,eval_X,eval_C,neg_add_cancel,order h.nz]

namespace Right
variable (h : Right P Q)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem partner (hp : Bound (dir 1 (-1)) P 24) : Bound (dir 1 (-1)) Q 30 := by
  obtain ⟨a,ha⟩ := top_exists (dir 1 (-1)) h.pn
  obtain ⟨b,hb⟩ := top_exists (dir 1 (-1)) h.qn
  apply hb.bound.mono
  by_contra! hh
  have he := h.guide (.inr (by decide)) (by rw [dir_zero]; omega) hb ha
  rw [dir_zero] at he
  have := ha.le hp
  omega

omit [CharZero K] in
theorem pure (hp : Bound (dir 1 2) P 96) (hv : idx 48 24 ∈ P.support)
    (hx : 0 < w 0) (hy : -w 0 < w 1) (hl : w 1 < 2*w 0) (hb : CornerBound w P 48 24) :
    ∃ z : K, PureCorner w P 48 24 z := by
  have ht := top_of_mem hb hv rfl
  let f := faceCol w (wt w (idx 48 24)) P
  have hn : f ≠ 0 := ht.faceCol_ne hx.ne'
  have hd : f.natDegree = 24 := by
    have hh := ht.faceCol_order hx.ne' hv rfl
    rw [idx_right] at hh
    obtain ⟨m,hm,he,hk⟩ := ht.faceCol_term hx.ne'
    have hh' := hp m hm
    rw [wt_dir] at hh'
    rw [wt_pair,wt_idx] at he
    have hi : (m 1:ℤ) ≤ 24 := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
      push_cast at he
      linear_combination w 0*hh' - he
    exact le_antisymm (by exact_mod_cast (hk ▸ hi : (f.natDegree:ℤ) ≤ 24)) hh
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f (by rw [degree_eq_natDegree hn,hd]; decide)
  have hs : 24 ∣ f.rootMultiplicity z := h.orders hx (by rw [wt_idx]; omega) ht z
  have ho := Nat.le_of_dvd ((rootMultiplicity_pos hn).mpr hz) hs
  exact ⟨z,full_multiplicity hn hd (le_antisymm ((order_le_degree f z).trans_eq hd) ho)⟩

end Right

end J2.ThreeNinetyOne.Eleven

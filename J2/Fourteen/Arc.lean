module

public import J2.Fourteen.Column
public import J2.Poles.ResidueCap
public import J2.Poles.CappedFace
public import J2.Transfer.Regular
public import J2.Light.Dual

/-! # The regular arc of the quintic output at any of the four integral outer faces -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

open Light Moment

def placed (s m : ℕ) (p : Polynomial K) (P : Plane K) :=
  subst (x K) (y K+along p) (reindex (dir s 1) m 1 P)

def Far (P : Plane K) :=
  Level (dir 5 1) P 60 ∨
  ∃ s l : ℕ, ∃ p : Polynomial K, 0 < s ∧ 0 < l ∧ s+l = 5 ∧ p.eval 0 ≠ 0 ∧
    Level (dir s 1) P 60 ∧ Deep l (l*12) (placed s 60 p P)

variable {s l : ℕ} {w : Weight}

namespace Column
variable [CharZero K] [IsAlgClosed K] (h : Column P Q f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem equation' : localJac 15 12 Q P = MvPolynomial.C (-J)*x K^25 := by
  rw [map_neg,neg_mul,← show localJac 12 15 P Q = MvPolynomial.C J*x K^25 from h.equation]
  unfold localJac
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem tall : Tall Q 15 2 (f^5) := by
  have hn := pow_ne_zero 5 h.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.second hn _,?_,by rw [natDegree_pow,h.degree]; decide⟩
  apply not_full_of_order hn (z := 0)
  · rw [order_pow h.monic.ne_zero,h.root]; decide
  · rw [order_pow h.monic.ne_zero,h.root,natDegree_pow,h.degree]; decide

theorem outer : Guides Q 15 P 12 12 ∧ OuterOrders Q 75 15 := by
  obtain ⟨hg,hv⟩ := h.tall.outer (layer_border h.first (pow_ne_zero _ h.monic.ne_zero) 12)
    (neg_ne_zero.mpr h.jn) (by decide : (↑(25:ℕ):ℤ) = 15+12-2) h.equation'
  refine ⟨hg,by decide,?_,?_⟩
  · rw [MvPolynomial.mem_support_iff,← border_coeff,h.second]
    have hd : (f^5).natDegree = 75 := by rw [natDegree_pow,h.degree]
    rw [← hd,coeff_natDegree,(h.monic.pow 5).leadingCoeff]
    exact one_ne_zero
  intro w a hy hx ha hp t
  have hh := (hv hy hx ha hp t).2
  omega

theorem guide (hy : 0 < w 1) (hw : w 0 < 5*w 1)
    (hq : Level w Q 75) : Level w P 60 := by
  obtain ⟨v,hv⟩ := top_exists w (fun he => (h.monic.pow 4).ne_zero (by rw [← h.first,he,map_zero]) : P ≠ 0)
  have he := h.outer.1 hy (by omega) (top_of_mem hq h.outer.2.vertex (by simp [wt_idx])) hv
  exact hv.bound.mono (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem placed_eq (hp : Level (dir s 1) P 60) (hq : Level (dir s 1) Q 75)
    (p : Polynomial K) :
    localJac (75-s*15) (60-s*12) (placed s 75 p Q) (placed s 60 p P) =
      MvPolynomial.C (-(s:K)*(-J))*x K^((134:ℤ)-s*25).toNat := by
  have hw : inward (-1) (-(s:ℤ)) = dir s 1 := by ext i; fin_cases i <;> simp
  have hu : Bound (inward (-1) (-(s:ℤ))) P 60 := by rw [hw]; simpa [Level] using hp
  have hv : Bound (inward (-1) (-(s:ℤ))) Q 75 := by rw [hw]; simpa [Level] using hq
  have he := inward_source (E := 15) (F := 12) (n := 25) hv hu h.equation'
  rw [hw,neg_mul,neg_mul,neg_add_eq_sub,neg_add_eq_sub] at he
  norm_num at he
  rw [placed,placed,localJac_subst_y]
  push_cast
  rw [he]
  simp [y,along_dy,sub_eq_add_neg]

theorem arc (hs : 0 < s) (hl : 0 < l) (he : s+l = 5)
    (hq : Level (dir s 1) Q 75) (hz : z ≠ 0)
    (ho : (faceCol (dir s 1) 75 Q).rootMultiplicity z = 15) : Far P := by
  have ht : Top (dir s 1) Q 75 :=
    top_of_mem (by simpa [Level] using hq) h.outer.2.vertex (by simp [wt_idx])
  obtain ⟨p,hp,hb⟩ := Arc.regular h.tall (layer_border h.first (pow_ne_zero _ h.monic.ne_zero) 12)
    h.equation' (neg_ne_zero.mpr h.jn) (by decide) ht (by omega) ho (by decide)
    hl (by omega) (by intro j; omega)
  have hu := h.guide (by simp) (by simp; omega) hq
  refine .inr ⟨s,l,p,hs,hl,he,hp.trans_ne hz,hu,?_⟩
  let v : Arc K := ⟨s,l,1,y K+along p,p.eval 0,by omega,by omega,by decide,
    by simp [border_along],by simp [along_dy,y]⟩
  have hv : Starts (placed s 75 p Q) 15 := by
    rw [← ho,← hp]; exact v.starts ht
  have hx := Arc.counterpart hv (by decide) (show (75:ℤ)-s*15 = l*(↑(15:ℕ)) by omega)
    hl (h.placed_eq hu hq p) (by omega)
    (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hs.ne')) (neg_ne_zero.mpr h.jn)) hb
  rw [show (60:ℤ)-s*12 = ↑(l*12:ℕ) by omega] at hx
  exact hx

theorem far (hp : Bound (axis 0) P 12) (hq : Bound (axis 0) Q 15)
    (hγ : 0 < γ) (hi : Bound (dir 1 γ) Q (75*↑γ)) : Far P := by
  have ho := h.outer.2
  rcases ho.capped_face hq hγ (t := 5) rfl hi with
    ht | ⟨s,hs,hs',ht,hm,hb⟩
  · left
    have hh : Level (dir 64 13) Q 75 := by
      intro d hd
      have := ht _ hd
      rw [wt_dir,dir_one] at this
      rw [wt_dir,dir_one]
      omega
    intro d hd
    have := h.guide (by decide) (by decide) hh d hd
    have hx := hp d hd
    rw [wt_axis] at hx
    rw [wt_dir,dir_one] at this ⊢
    omega
  have hf : Top (dir s 1) Q 75 := top_of_mem (by simpa [Level] using ht)
    ho.vertex (by simp [wt_idx])
  have hn := hf.faceCol_ne (by simp; omega)
  have hd : (faceCol (dir s 1) 75 Q).natDegree = 75 :=
    by simpa using ht.faceCol_degree ho.vertex (by simp; omega) (by simp)
  change (faceCol (dir s 1) 75 Q).rootMultiplicity 0 + s*15 = 75 at hm
  have hg : Gaps 1 (faceCol (dir s 1) 75 Q) := fun _ _ _ _ _ => by omega
  obtain ⟨z,hz,hl,_⟩ := hg.order_at_zero hn (by omega)
  exact h.arc hs (by omega : 0 < 5-s) (by omega) ht hz (le_antisymm (hb z hz)
    (Nat.le_of_dvd hl (ho.orders (by simp) (by simp; omega) (by simp; omega) hf z)))

end Column

end J2.Fourteen

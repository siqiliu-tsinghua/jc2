module

public import J2.ElevenFive.Exterior
public import J2.Poles.CappedFace
public import J2.Transfer.Regular
public import J2.Light.Dual

/-! # Folding all three outer alternatives along one regular arc -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

open Light Moment

def placed (s m : ℕ) (p : Polynomial K) (P : Plane K) :=
  subst (x K) (y K+along p) (reindex (dir s 1) m 1 P)

def Far (P : Plane K) :=
  Level (dir 3 1) P 36 ∨
  ∃ s l : ℕ, ∃ p : Polynomial K, 0 < s ∧ 0 < l ∧ s+l = 3 ∧ p.eval 0 ≠ 0 ∧
    Level (dir s 1) P 36 ∧ Deep l (l*12) (placed s 36 p P)

variable {s l : ℕ} {w : Weight}

namespace Data
variable [CharZero K] [IsAlgClosed K] (h : Data P Q R f J)
include h

theorem guide (hy : 0 < w 1) (hw : w 0 < 3*w 1)
    (hq : Level w Q 60) : Level w P 36 := by
  obtain ⟨v,hv⟩ := top_exists w (fun he => (h.monic.pow 3).ne_zero (by rw [← h.first,he,map_zero]) : P ≠ 0)
  have he := h.outer.1 hy (by omega) (top_of_mem hq h.outer.2.vertex (by simp [wt_idx])) hv
  exact hv.bound.mono (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem placed_eq (hp : Level (dir s 1) P 36) (hq : Level (dir s 1) Q 60)
    (p : Polynomial K) :
    localJac (60-s*20) (36-s*12) (placed s 60 p Q) (placed s 36 p P) =
      MvPolynomial.C (-(s:K)*(-J))*x K^((95:ℤ)-s*29).toNat := by
  have hw : inward (-1) (-(s:ℤ)) = dir s 1 := by ext i; fin_cases i <;> simp
  have hu : Bound (inward (-1) (-(s:ℤ))) P 36 := by rw [hw]; simpa [Level] using hp
  have hv : Bound (inward (-1) (-(s:ℤ))) Q 60 := by rw [hw]; simpa [Level] using hq
  have he := inward_source (E := 20) (F := 12) (n := 29) hv hu h.equation'
  rw [hw,neg_mul,neg_mul,neg_add_eq_sub,neg_add_eq_sub] at he
  norm_num at he
  rw [placed,placed,localJac_subst_y]
  push_cast
  rw [he]
  simp [y,along_dy,sub_eq_add_neg]

theorem arc (hs : 0 < s) (hl : 0 < l) (he : s+l = 3)
    (hq : Level (dir s 1) Q 60) (hz : z ≠ 0)
    (ho : (faceCol (dir s 1) 60 Q).rootMultiplicity z = 20) : Far P := by
  have ht : Top (dir s 1) Q 60 :=
    top_of_mem (by simpa [Level] using hq) h.outer.2.vertex (by simp [wt_idx])
  obtain ⟨p,hp,hb⟩ := Arc.regular h.tall (layer_border h.first (pow_ne_zero _ h.monic.ne_zero) 12)
    h.equation' (neg_ne_zero.mpr h.jn) (by decide) ht (by omega) ho (by decide)
    hl (by omega) (by intro j; omega)
  have hu := h.guide (by simp) (by simp; omega) hq
  refine .inr ⟨s,l,p,hs,hl,he,hp.trans_ne hz,hu,?_⟩
  let v : Arc K := ⟨s,l,1,y K+along p,p.eval 0,by omega,by omega,by decide,
    by simp [border_along],by simp [along_dy,y]⟩
  have hv : Starts (placed s 60 p Q) 20 := by
    rw [← ho,← hp]; exact v.starts ht
  have hx := Arc.counterpart hv (by decide) (show (60:ℤ)-s*20 = l*(↑(20:ℕ)) by omega)
    hl (h.placed_eq hu hq p) (by omega)
    (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hs.ne')) (neg_ne_zero.mpr h.jn)) hb
  rw [show (36:ℤ)-s*12 = ↑(l*12:ℕ) by omega] at hx
  exact hx

theorem far (hp : Bound (axis 0) P 12) (hq : Bound (axis 0) Q 20) : Far P := by
  have ho := h.outer.2.outer
  rcases ho.capped_face hq (by decide) (t := 3) rfl h.table.second with
    ht | ⟨s,hs,hs',ht,hm,hb⟩
  · left
    have hh : Level (dir 38 13) Q 60 := by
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
  have hf : Top (dir s 1) Q 60 := top_of_mem (by simpa [Level] using ht)
    ho.vertex (by simp [wt_idx])
  have hn := hf.faceCol_ne (by simp; omega)
  have hd : (faceCol (dir s 1) 60 Q).natDegree = 60 :=
    by simpa using ht.faceCol_degree ho.vertex (by simp; omega) (by simp)
  change (faceCol (dir s 1) 60 Q).rootMultiplicity 0 + s*20 = 60 at hm
  have hg : Gaps 1 (faceCol (dir s 1) 60 Q) := fun _ _ _ _ _ => by omega
  obtain ⟨z,hz,hl,_⟩ := hg.order_at_zero hn (by omega)
  exact h.arc hs (by omega : 0 < 3-s) (by omega) ht hz (le_antisymm (hb z hz)
    (Nat.le_of_dvd hl (ho.orders (by simp) (by simp; omega) (by simp; omega) hf z)))

end Data

end J2.ElevenFive

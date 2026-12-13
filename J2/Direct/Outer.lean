module

public import J2.Direct.Input

/-! # The mixed triple column forces pure powers above the diagonal -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight}
  {α p q J : K} {k r s l m n : ℕ}

theorem Guides.diagonal (h : Guides P m Q n n) (hm : 0 < m)
    (hx : idx 0 m ∈ P.support) (hn : Q ≠ 0) (hp : Bound ordinary P m) :
    Bound ordinary Q n := by
  let w := dir ((n:ℤ)+1) ((n:ℤ)+2)
  have hw : w 0 = n+1 := rfl
  have hv : w 1 = n+2 := rfl
  have hh : Level w P m := by
    intro d hd
    have ht := hp d hd
    rw [wt_ordinary,degree_pair] at ht
    rw [wt_pair,hw,hv]
    push_cast at ht
    nlinarith
  have ht := top_of_mem hh hx (by simp [wt_idx])
  obtain ⟨b,hb⟩ := top_exists w hn
  have he := h (show 0 < w 1 by omega)
    (by rw [hw,hv]; nlinarith : w 0*m < m*w 1) ht hb
  have h₁ : b = n*w 1 := by
    apply mul_left_cancel₀ (show (m:ℤ) ≠ 0 by omega)
    linear_combination he
  intro d hd
  have h₂ := hb.bound _ hd
  rw [wt_pair,h₁,hw,hv] at h₂
  rw [wt_ordinary,degree_pair]
  push_cast
  by_contra! hgt
  nlinarith

namespace Direct
open Triple (mother scaled_order scaled_degree scaled_ne)

variable (h : Pair k r s P Q α p q J)
include h

theorem Pair.vertex : idx 0 (r*4) ∈ P.support :=
  ((layer_border h.first (scaled_ne h.pn α r) (↑(r*4:ℕ))).corner
    (i := 0) (by simp) rfl (scaled_degree h.pn α r)).1

theorem Pair.translate (hl : 2 ≤ l) (z : K) :
    Pair k r s (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) α p q J := by
  have hs := h.family.right
  have hb := bound_shiftY (w := inward (↑(4*k+1:ℕ)) s) (n := l)
    (by rw [inward_zero,inward_one,mul_neg]
        have := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ l by omega) (Int.natCast_nonneg s)
        omega) z
  refine ⟨h.family,h.an,h.pn,h.qn,h.jn,?_,?_,?_,h.lowP.subst (bound_x _ _) hb,h.lowQ.subst (bound_x _ _) hb⟩
  · rw [border_subst,h.first]; simp [shiftY,show l ≠ 0 by omega]
  · rw [border_subst,h.second]; simp [shiftY,show l ≠ 0 by omega]
  · rw [localJac_subst_y,h.equation]
    simp [shiftY,x,y]

theorem Pair.tall : Tall P (↑(r*4:ℕ)) 3 (Polynomial.C p*mother α^r) := by
  have hr := h.family.left
  have hn := scaled_ne h.pn α r
  have hd := scaled_degree h.pn α r
  refine ⟨by omega,by decide,layer_border h.first hn _,?_,by omega⟩
  have ho := scaled_order h.pn h.an r
  exact not_full_of_order hn (z := -α) (by omega) (by omega)

variable [CharZero K] [IsAlgClosed K]

theorem Pair.outer : Guides P (↑(r*4:ℕ)) Q (↑(s*4:ℕ)) (↑(s*4:ℕ)) ∧
    ∀ ⦃w A⦄, 0 < w 1 → w 0 ≠ 0 → w 0*(↑(r*4:ℕ):ℤ) < A → Top w P A →
      ∀ z : K, r*4 ∣ (faceCol w A P).rootMultiplicity z := by
  have hs := h.family.right
  obtain ⟨hg,ht⟩ := h.tall.outer (layer_border h.second (scaled_ne h.qn α s) _)
    h.jn (by omega : (↑((r+s)*4-3:ℕ):ℤ) = ↑(r*4:ℕ)+↑(s*4:ℕ)-3) h.equation
  refine ⟨hg,?_⟩
  intro w A hw hx ha hp z
  obtain ⟨h₁,h₂⟩ := ht hw hx ha hp z
  have hd := dvd_sub h₁ (dvd_mul_of_dvd_right h₂ (↑(4*k+1:ℕ):ℤ))
  rw [← mul_assoc,← sub_mul,show (↑(s*4:ℕ):ℤ)-↑(4*k+1:ℕ)*3 = 1 by omega,one_mul] at hd
  exact_mod_cast hd

theorem Pair.pure (hw : 0 < w 0) (ha : w 0 < w 1)
    (hp : Level w P (r*4)) : ∃ z : K, PureRow w P (r*4) z := by
  have hr := h.family.left
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hn := ht.faceCol_ne hw.ne'
  have hd := hp.faceCol_degree h.vertex hw (hw.trans ha)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (by rw [Polynomial.degree_eq_natDegree hn,hd]; simp; omega)
  have hh := h.outer.2 (hw.trans ha) hw.ne' (by
    rw [mul_comm (w 0)]
    exact mul_lt_mul_of_pos_left ha (by omega : 0 < (↑(r*4:ℕ):ℤ))) ht z
  have ht' := Nat.le_of_dvd ((Polynomial.rootMultiplicity_pos hn).mpr hz) hh
  exact ⟨z,full_multiplicity hn hd (le_antisymm ((order_le_degree _ _).trans_eq hd) ht')⟩

theorem Pair.lower (hl : 1 ≤ l) (hp : Level (dir 1 l) P (r*4)) :
    ∃ U V : Plane K, Pair k r s U V α p q J ∧ Bound ordinary U (↑(r*4:ℕ)) ∧
      Bound ordinary V (↑(s*4:ℕ)) := by
  induction l,hl using Nat.le_induction generalizing P Q with
  | base =>
    have he : dir 1 (↑(1:ℕ)) = ordinary := by funext i; simp [dir,ordinary]
    rw [he] at hp
    have hb : Bound ordinary P (↑(r*4:ℕ)) := by simpa [Level,ordinary] using hp
    have hn : Q ≠ 0 := fun hz => scaled_ne h.qn α s (h.second.symm.trans (by rw [hz,map_zero]))
    exact ⟨P,Q,h,hb,h.outer.1.diagonal (by have := h.family.left; omega) h.vertex hn hb⟩
  | succ n hn ih =>
    obtain ⟨z,hz⟩ := h.pure (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := n+1) (by simp)
    have hh := h.translate (show 2 ≤ n+1 by omega) z
    refine ih hh (advance hb hm (by have := h.family.left; omega) (by simp) rfl (by simp) ?_)
    intro u t hu ht h₁
    apply hh.pure _ _ h₁
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

end Direct
end J2

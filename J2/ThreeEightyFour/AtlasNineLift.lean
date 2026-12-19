module

public import J2.ThreeEightyFour.AtlasNineOrders
import J2.Approx.Lift

/-! # A total-degree eight square root through all nine leading rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

def mother (L : K[X]) (z : K) := (X^2*L).comp (X+C (z^4))

omit [CharZero K] [IsAlgClosed K] in
theorem shifted_row {g : K[X]}
    (hr : PowerRow 2 (subst (x K) (quint a b c z w) U) i g) :
    PowerRow 2 U i (g.comp (X-C z)) := by
  let V := 2*y K - quint a b c z w
  have he : subst (x K) V (subst (x K) (quint a b c z w) U) = U := by
    rw [subst_subst,subst_x]
    have hv : subst (x K) V (quint a b c z w) = y K := by
      simp only [quint,stem,map_sub,map_add,map_mul,map_pow,subst_y,subst_C,subst_x]
      unfold V quint stem
      simp only [map_mul]
      ring
    rw [hv,subst_id]
  have hb : border V = X-C z := by simp [V,quint,stem,map_ofNat]; ring
  obtain ⟨S,T,hh,hT⟩ := hr.repr
  have hh' := congrArg (subst (x K) V) hh
  rw [map_sub,map_pow,he,map_mul,map_pow,subst_x] at hh'
  refine ⟨hr.pos,?_,_,_,hh',by rw [border_subst,hT,hb]⟩
  rw [sub_eq_add_neg,← map_neg]
  exact mt comp_X_add_C_eq_zero_iff.mp hr.nz

theorem Stage.nine_lift (h : Stage P Q f L J [4,2]) (p : Places f L z v)
    (ho : onDisk R = y K^16*P) (hR : Bound (inward 4 1) R (-16))
    (hb : border R = (X^2*L)^2) (hu : (border U).natDegree = 4)
    (hd : x K^4 ∣ focus 1 1 8 (center z P)-U^2)
    (hc : W = subst (x K) (quint a b c (z^4) w) R) (hw : Level (dir 1 1) W 16) :
    ∃ S, border S = mother L z ∧ Level (dir 1 1) S 8 ∧ x K^9 ∣ W-S^2 := by
  have hm : (mother L z).natDegree = 8 := by
    have hl : L.natDegree = 6 := by rw [← Opposite.masses_total,h.orders]; rfl
    rw [mother,natDegree_comp,natDegree_X_add_C,natDegree_mul (pow_ne_zero _ X_ne_zero)
      h.orbit.ne,natDegree_X_pow,hl]
  have he : border W = mother L z^2 := by
    rw [hc,border_subst,hb,pow_comp]
    simp [quint,stem,mother]
  have hn : mother L z ≠ 0 := by intro e; rw [e,natDegree_zero] at hm; contradiction
  refine Approx.lift (by decide) hn hm he hw ?_
  intro i g hi hg _
  rw [hc] at hg
  obtain ⟨u,hg'⟩ := h.nine_orders p ho hR hb hu hd (shifted_row hg) (by omega)
  rw [show 2-1 = 1 by decide,pow_one]
  refine ⟨u.comp (X+C (z^4)),?_⟩
  have ht := congrArg (fun F : K[X] => F.comp (X+C (z^4))) hg'
  simp only [comp_assoc,sub_comp,X_comp,C_comp,add_sub_cancel_right,comp_X,mul_comp] at ht
  rw [mother,mul_comp]
  exact ht

end J2.ThreeEightyFour.Atlas

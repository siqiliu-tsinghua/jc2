module

public import J2.Poles.Translate
public import J2.Poles.WideCap
public import J2.Poles.Descent
public import J2.Local.Right

/-! # Horizontal degree bounds from a surviving residue in a wide full column -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Residue Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R : Plane K} {f : Polynomial K} {J z : K}
  {r s m n E F D c B γ p : ℕ}

theorem OuterOrders.difference (h : OuterOrders P m E) (hγ : 0 < γ)
    (ht : Table P Q R m n γ) (hj : Source P Q E F c)
    (hc : c ≤ E+F) (hv : E < c*m) (hm : E < m) (hf : E ≤ F)
    (hn : m+(F-E) ≤ n) (hr : entry R (F-E) (m-1) ≠ 0) : OuterWitness P m E γ := by
  have hx := Nat.mul_le_mul_left m (show 1 ≤ γ from hγ)
  have hy := Nat.mul_le_mul_left n (show 1 ≤ γ from hγ)
  rw [mul_one] at hx hy
  let G := m*γ-E
  let H := n*γ-F
  have he : E+G = m*γ := by unfold G; omega
  have hf' : F+H = n*γ := by unfold H; omega
  have hs := ht.source hj (by exact_mod_cast hc) he hf'
  have hl : ((γ:ℤ)-c)*m ≤ G := by
    have h₁ : (E:ℤ)+G = m*γ := by exact_mod_cast he
    have h₂ : (E:ℤ) < c*(m:ℤ) := by exact_mod_cast hv
    rw [sub_mul,mul_comm (γ:ℤ)]; omega
  have hh : G ≤ H := by
    have h₁ := Nat.mul_le_mul_right γ hn
    rw [Nat.add_mul] at h₁
    have h₂ := Nat.le_mul_of_pos_right (F-E) hγ
    omega
  apply h.detect (by omega) ht hγ hs.single hl hr
    (d := H+γ-G) _ (by omega) (by omega)
  rw [Nat.sub_mul,one_mul]
  have := Nat.le_mul_of_pos_left γ (show 0 < m by omega)
  omega

namespace Data

variable (h : Data r s D c B γ P Q R f J)
include h

theorem outer_orders (hc : 0 < c) (hg : D.Coprime c) (hl : D < B)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B) :
    Guides P (↑(r*D:ℕ)) Q (↑(s*D:ℕ)) (↑(s*D:ℕ)) ∧ OuterOrders P (r*B) (r*D) := by
  have h₁ : 0 < r := Nat.lt_trans (by decide) h.left
  have hn := pow_ne_zero r h.monic.ne_zero
  have he := Nat.mul_pos h₁ h.dp
  have ht : Tall P (↑(r*D:ℕ)) c (f^r) := by
    refine ⟨by exact_mod_cast he,by exact_mod_cast hc,layer_border h.first hn _,
      not_full_of_order hn (z := z) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero]; exact Nat.mul_pos h₁ hz
    · rw [order_pow h.monic.ne_zero,natDegree_pow,h.degree]; exact Nat.mul_lt_mul_of_pos_left hu h₁
    · rw [natDegree_pow,h.degree]
      exact_mod_cast (Nat.mul_lt_mul_of_pos_left hl h₁).trans_le (Nat.le_mul_of_pos_left _ hc)
  obtain ⟨hguide,horder⟩ := ht.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.jn (by rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]) h.equation
  refine ⟨hguide,he,?_,?_⟩
  · apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,h.first,← h.degree,← natDegree_pow,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  intro w A hw hx ha hp a
  obtain ⟨h₂,h₃⟩ := horder hw hx ha hp a
  rw [← Nat.cast_mul,Int.natCast_dvd_natCast] at h₂ h₃
  let k := (faceCol w A P).rootMultiplicity a
  have h₄ : r ∣ s*k := by
    apply (mul_dvd_mul_iff_right h.dp.ne').mp
    rwa [mul_right_comm s]
  obtain ⟨l,hk⟩ := h.coprime.dvd_of_dvd_mul_left h₄
  change r*D ∣ c*k at h₃
  rw [hk,mul_left_comm] at h₃
  change r*D ∣ k
  rw [hk]
  exact Nat.mul_dvd_mul_left _ (hg.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left h₁.ne').mp h₃))

theorem witness (hγ : 0 < γ) (hc : 0 < c) (hg : D.Coprime c) (hl : D < B)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B)
    (hr : entry R (s*D-r*D) (r*B-1) ≠ 0) :
    OuterWitness P (r*B) (r*D) γ := by
  have h₁ : 0 < r := Nat.lt_trans (by decide) h.left
  have h₂ := Nat.mul_lt_mul_of_pos_left hl h₁
  apply (h.outer_orders hc hg hl hz hu).2.difference hγ h.table h.source
    (by rw [← add_mul]; exact h.bound) (h₂.trans_le (Nat.le_mul_of_pos_left _ hc)) h₂
    (Nat.mul_le_mul_right _ h.right.le) _ hr
  rw [← Nat.sub_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl.le) _).trans_eq
    (by rw [← add_mul,Nat.add_sub_of_le h.right.le])

/-- Once the residue at F−E survives, all the required changes of coordinates
are polynomial shears. They preserve both the clock and the mother. -/
theorem bounds_of_residue (hγ : 0 < γ) (hc : 0 < c) (hg : D.Coprime c)
    (hp : 4 ≤ p) (hb : B = p*D+D)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B)
    (hr : entry R (s*D-r*D) (r*B-1) ≠ 0) :
    ∃ U V W, Data r s D c B γ U V W f J ∧
      Bound (axis 0) U (↑(r*D:ℕ)) ∧ Bound (axis 0) V (↑(s*D:ℕ)) := by
  have h₁ : 0 < r := Nat.lt_trans (by decide) h.left
  have h₂ := Nat.mul_pos h₁ h.dp
  have h₃ := Nat.mul_pos (h₁.trans h.right) h.dp
  have hl : D < B := by rw [hb]; exact Nat.lt_add_of_pos_left (Nat.mul_pos (by omega) h.dp)
  have hm : r*B = p*(r*D)+r*D := by rw [hb,mul_add,mul_left_comm]
  have hd := Nat.mul_lt_mul_of_pos_left hl h₁
  let A : Plane K → Prop := fun U =>
    ∃ V W, Data r s D c B γ U V W f J ∧ entry W (s*D-r*D) (r*B-1) ≠ 0
  have ha : ∀ ⦃U⦄, A U → OuterWitness U (r*B) (r*D) γ := by
    rintro U ⟨V,W,g,hw⟩
    exact g.witness hγ hc hg hl hz hu hw
  obtain ⟨U,⟨V,W,g,_⟩,hb'⟩ := OuterWitness.descend hd
    (by rw [hm]; exact dvd_add (dvd_mul_left _ _) (dvd_refl _)) A ha
    (by
      rintro U l a ⟨V,W,g,hw⟩ hl hu
      exact ⟨_,_,g.shear hl hu a,by rw [Low.shear_entry g.table.low (h₂.trans hd)]; exact hw⟩)
    (fun _ h₁ => (ha h₁).cap_of_mono hp hm)
    (show A P from ⟨Q,R,h,hr⟩) hγ le_rfl h.table.first
  obtain ⟨guide,order⟩ := g.outer_orders hc hg hl hz hu
  exact ⟨U,V,W,g,hb',guide.right (by exact_mod_cast h₂) (by exact_mod_cast h₃) order.vertex
    (h₂.trans hd) hb' g.table.monic.bound⟩

end Data
end J2.Poles

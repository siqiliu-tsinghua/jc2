module

public import J2.Local.Transport
public import J2.Local.Column

/-! # Descent of all slopes above the ordinary diagonal

Only the first border needs to have more than one distinct root. The
second border is recovered from the differential equation. Both the
borders and a prescribed lower half-plane survive the descent.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w v : Weight}
  {m n i l : ℕ} {c a b : ℤ} {J : K} {f g : Polynomial K}

structure AxisData (m n : ℕ) (c : ℤ) (i : ℕ) (P Q : Plane K)
    (f g : Polynomial K) (J : K) : Prop where
  first : border P = f
  second : border Q = g
  fn : f ≠ 0
  gn : g ≠ 0
  mp : 0 < m
  degree : f.natDegree = m
  mixed : ∀ z : K, f.rootMultiplicity z ≠ f.natDegree
  cp : 1 < c
  index : (i:ℤ) = m+n-c
  coprime : ∀ r : ℤ, (m:ℤ) ∣ (n:ℤ)*r → (m:ℤ) ∣ c*r → (m:ℤ) ∣ r
  jn : J ≠ 0
  equation : localJac m n P Q = C J*x K^i

namespace AxisData

variable (h : AxisData m n c i P Q f g J)
include h

theorem column : AxisColumn P m f :=
  ⟨by exact_mod_cast h.mp,layer_border h.first h.fn _,by rw [h.degree],h.mixed⟩

theorem source :
    Layer 0 1 (m+(n:ℤ)) (localJac m n P Q) c (Polynomial.C J) := by
  rw [h.equation]
  have ht := (layer_border (P := C J) (f := Polynomial.C J) (by simp)
    (Polynomial.C_ne_zero.mpr h.jn) c).pad (L := m+(n:ℤ)) (by have := h.index; omega)
  rw [← h.index,Int.toNat_natCast,mul_comm] at ht
  exact ht

theorem weight (w : Weight) :
    Bound w (localJac m n P Q) ((m+(n:ℤ)-c)*w 0+(c-c)*w 1) := by
  rw [h.equation,← h.index,sub_self,zero_mul,add_zero]
  exact ((bound_x _ _).pow _).C_mul _

theorem translate (hl : 2 ≤ l) (z : K) :
    AxisData m n c i (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) f g J := by
  refine ⟨?_,?_,h.fn,h.gn,h.mp,h.degree,h.mixed,h.cp,h.index,h.coprime,h.jn,?_⟩
  · rw [border_subst,h.first]; simp [shiftY,show l ≠ 0 by omega]
  · rw [border_subst,h.second]; simp [shiftY,show l ≠ 0 by omega]
  · rw [localJac_subst_y,h.equation]
    simp [shiftY,x,y]

variable [CharZero K] [IsAlgClosed K]

theorem pure (hw : 0 < w 0) (ha : w 0 < w 1) (hp : Level w P m) :
    ∃ z : K, PureRow w P m z :=
  h.column.pure h.cp (layer_border h.second h.gn _) h.source
    (by rw [sub_self]; exact rowRel_C _ _ _) hw ha hp (h.weight _) h.coprime

theorem other (hw : 0 < w 0) (ha : w 0 < w 1) (hp : Level w P m) : Level w Q n := by
  have hq := (h.column.outer h.cp (layer_border h.second h.gn _) h.source
    (by rw [sub_self]; exact rowRel_C _ _ _) hw ha hp (h.weight _)).1
  simpa using hq

theorem other_diag (hp : Bound ordinary P m) : Bound ordinary Q n := by
  have hb : Level (dir ((n:ℤ)+1) ((n:ℤ)+2)) P m := by
    intro d hd
    have h₁ := hp d hd
    rw [wt_ordinary,degree_pair] at h₁
    rw [wt_dir,dir_one]
    have h₂ : (d 0:ℤ)+d 1 ≤ (m:ℤ) := by exact_mod_cast h₁
    linear_combination (↑n+2:ℤ)*h₂ + Int.natCast_nonneg (d 0)
  have hq := h.other (by rw [dir_zero]; omega) (by rw [dir_zero,dir_one]; omega) hb
  intro d hd
  have h₁ := hq d hd
  rw [wt_dir,dir_one] at h₁
  rw [wt_ordinary,degree_pair]
  by_contra! hlt
  have h₂ : (n:ℤ)+1 ≤ (d 0:ℤ)+d 1 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ (n:ℤ)+1 by omega)
  nlinarith

theorem lower_keep (hl : 1 ≤ l) (hp : Level (dir 1 l) P m)
    {R : Plane K → Plane K → Prop} (hR : R P Q)
    (step : ∀ (U V : Plane K) (r : ℕ) (z : K), 2 ≤ r → R U V → PureRow (dir 1 r) U m z →
      R (subst (x K) (shiftY r z) U) (subst (x K) (shiftY r z) V)) :
    ∃ U V : Plane K, AxisData m n c i U V f g J ∧ R U V ∧
      Bound ordinary U m ∧ Bound ordinary V n := by
  induction l,hl using Nat.le_induction generalizing P Q with
  | base =>
    have he : dir 1 (↑(1:ℕ)) = ordinary := by funext i; simp [dir,ordinary]
    rw [he] at hp
    simp only [show ordinary 1 = 1 from rfl, Level,mul_one] at hp
    exact ⟨P,Q,h,hR,hp,h.other_diag hp⟩
  | succ r hr ih =>
    obtain ⟨z,hz⟩ := h.pure (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := r+1) (by simp)
    have ht : 2 ≤ r+1 := by omega
    have hh := h.translate ht z
    refine ih hh (advance hb hm h.mp (by simp) rfl (by simp) ?_)
      (step _ _ _ _ ht hR hz)
    intro u t hu ht' h₁
    apply hh.pure _ _ h₁
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

theorem lower (hl : 1 ≤ l) (hp : Level (dir 1 l) P m)
    (hv : ∀ t : ℕ, 2 ≤ t → (t:ℤ)*v 0 ≤ v 1)
    (hlp : Bound v P a) (hlq : Bound v Q b) :
    ∃ U V : Plane K, AxisData m n c i U V f g J ∧ Bound v U a ∧ Bound v V b ∧
      Bound ordinary U m ∧ Bound ordinary V n := by
  obtain ⟨U,V,hh,⟨hu,hv'⟩,h₁,h₂⟩ :=
    h.lower_keep (R := fun U V => Bound v U a ∧ Bound v V b) hl hp ⟨hlp,hlq⟩ (by
      intro F G r z hr hw _
      have hs := bound_shiftY (hv _ hr) z
      exact ⟨hw.1.subst (bound_x _ _) hs,hw.2.subst (bound_x _ _) hs⟩)
  exact ⟨U,V,hh,hu,hv',h₁,h₂⟩

end AxisData
end J2

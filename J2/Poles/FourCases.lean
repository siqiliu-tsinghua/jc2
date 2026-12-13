module

public import J2.Poles.FourRange
public import J2.Local.Diagonal

/-! # Four-step alternatives at the diagonal and the quadratic face -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Poles
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P : Plane K} {E m p γ : ℕ} {w : Weight}

omit [CharZero K] [IsAlgClosed K] in
theorem zero_mono (hp : Level w P m) (hv : idx 0 m ∈ P.support) (hx : 0 < w 0) (hy : 0 < w 1)
    (ho : (faceCol w (m*w 1) P).rootMultiplicity 0 = m) : MonoRow w P m := by
  have hr : PureRow w P m 0 := full_multiplicity
    ((top_of_mem hp hv (by simp [wt_idx])).faceCol_ne hx.ne') (hp.faceCol_degree hv hx hy) ho
  have hc : PureCorner w P 0 m 0 := by simpa [PureCorner,PureRow,wt_idx] using hr
  simpa [MonoCorner,MonoRow,wt_idx] using pure_corner_zero hx.ne' hc

/-- The equality case with two nonzero conjugate centers. -/
def QuadraticPair (P : Plane K) (m E : ℕ) : Prop :=
  Level (dir 2 1) P m ∧ ∃ z : K, z ≠ 0 ∧
    (faceCol (dir 2 1) m P).rootMultiplicity z = 2*E ∧
    Bound (inward 1 1) (center z (reindex (dir 2 1) m 1 P)) (-↑(2*E:ℕ))

namespace OuterWitness
variable (h : OuterWitness P m E γ) (hm : m = 4*E)
include h hm

omit [CharZero K] [IsAlgClosed K] in
theorem four_tilt (hp : Level (dir 1 1) P m) :
    ∃ z : K, Level (dir 1 1) (tilt z P) m ∧
      (MonoRow (dir 1 1) (tilt z P) m ∨ Bound (axis 0) (tilt z P) E) := by
  have he := h.ep
  obtain ⟨z,k,_,hk,hdiv,hz,ht,hs⟩ := h.witness (by decide) (by decide)
    (by simp; omega) (by simp; exact h.scale) hp
  refine ⟨z,hp.tilt (by decide) z,?_⟩
  by_cases hh : k = m
  · have hh' : PureRow (dir 1 1) P m z := full_multiplicity
      ((top_of_mem hp h.vertex (by simp [wt_idx])).faceCol_ne (by decide))
      (hp.faceCol_degree h.vertex (by decide) (by decide)) (hz.trans hh)
    exact .inl (hh'.translate hp (by decide) (n := 1) (by decide)).2
  · have hmn : E ∣ m := hm ▸ dvd_mul_left _ _
    have := Nat.le_of_dvd (show 0 < m-k by omega) (Nat.dvd_sub hmn hdiv)
    simp only [dir_zero,dir_one,mul_one,one_mul] at hs ht
    exact .inr ((Bound.after_shear (b := ↑k) (show Bound (dir 1 1) P m by
      simpa [Level] using hp) z (hs (by omega))).mono (by omega))

theorem four_cap (hp : Level (dir 1 1) P m) (hmono : MonoRow (dir 1 1) P m) :
    Bound (axis 0) P E ∨ QuadraticPair P m E := by
  have he := h.ep
  have hu : Level (dir 2 1) P m := h.jump_four hm (p := 1) (by decide) (by decide) hp hmono
  obtain ⟨z,k,_,hk,_,hz,ht,hs⟩ := h.witness (by decide) (by decide)
    (by simp; omega) (by simp; have := h.scale; omega) hu
  have hd := hu.faceCol_degree h.vertex (by decide) (by decide)
  have hg : Gaps 2 (faceCol (dir 2 1) (m*dir 2 1 1) P) :=
    separated (p := 1) (by decide) (by decide)
  simp only [dir_zero,dir_one,mul_one,one_mul] at ht hs hd hz hg
  by_cases hne : z = 0
  · subst z
    left
    by_cases hfull : k = m
    · have hu' := zero_mono hu h.vertex (by decide) (by decide) (by simpa [hz] using hz.trans hfull)
      exact h.toOuterOrders.cap (k := 3) (by decide) (by omega)
        (h.jump_four hm (p := 2) (by decide) (by decide) hu hu')
    have hh : Top (dir 2 1) P m := top_of_mem (by simpa [Level] using hu)
      h.vertex (by simp [wt_idx])
    obtain ⟨w,_,hw,hk'⟩ := hg.order_at_zero (hh.faceCol_ne (by decide)) (by rw [hd,hz]; omega)
    have := Nat.le_of_dvd hw (h.orders (by decide) (by decide) (by simp; omega) hh w)
    rw [hd,hz] at hk'
    exact sharp_zero hu (p := 2) (by decide) (k := k) (E := E)
      (by simp; omega) (hs (by omega))
  · have hh := hg.order_bound hne
    rw [hd,hz] at hh
    have heq : k = 2*E := by omega
    exact .inr ⟨hu,z,hne,hz.trans heq,by rw [← heq]; exact hs (by omega)⟩

theorem short_root (hp : 1 ≤ p) (hp' : p ≤ 3)
    (hl : Level (dir p 1) P m) (hb : Bound (axis 0) P E) :
    MonoRow (dir p 1) P m ∨
    ∃ z : K, z ≠ 0 ∧ (faceCol (dir p 1) m P).rootMultiplicity z = E := by
  have he := h.ep
  have hx : 0 < dir p 1 0 := by simp; omega
  have hd : (faceCol (dir p 1) m P).natDegree = m := by
    simpa using hl.faceCol_degree h.vertex hx (by simp)
  have ht : Top (dir p 1) P m := top_of_mem (by simpa [Level] using hl)
    h.vertex (by simp [wt_idx])
  have hn := ht.faceCol_ne hx.ne'
  by_cases ho : (faceCol (dir p 1) m P).rootMultiplicity 0 = m
  · exact .inl (zero_mono hl h.vertex hx (by simp) (by simpa using ho))
  have hg : Gaps p (faceCol (dir p 1) m P) := by
    simpa only [Nat.sub_add_cancel hp] using separated (P := P) (p := p-1) (A := m)
      (w := dir p 1) (by simp) (by simp; omega)
  obtain ⟨z,hz,hv,hs⟩ := hg.order_at_zero hn
    (lt_of_le_of_ne (order_le_degree _ _) (by rwa [hd]))
  have hpos : dir p 1 0*E < (m:ℤ) := by
    rw [dir_zero,← Nat.cast_mul,hm]
    exact Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_right (by omega) he)
  have hle := Nat.le_of_dvd hv (h.orders (by simp) hx.ne' hpos ht z)
  refine .inr ⟨z,hz,Nat.le_antisymm ?_ hle⟩
  rw [hd,row_order_zero] at hs
  obtain ⟨d,hd',hd''⟩ := profile_hit (i := 1) (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn)
  obtain ⟨hd',ht'⟩ := mem_face_iff.mp hd'
  have hu := hb d hd'
  rw [wt_axis] at hu
  rw [wt_dir,mul_one,← Nat.cast_mul,← Nat.cast_add] at ht'
  have hm' := Int.ofNat_inj.mp ht'
  apply Nat.le_of_mul_le_mul_left _ hp
  have hh := Nat.mul_le_mul_left p (Int.ofNat_le.mp hu)
  rw [mul_comm p (d 0)] at hh
  change d 1 = (faceCol (dir p 1) m P).natTrailingDegree at hd''
  omega

theorem four_origin (hp : Level (dir 1 1) P m) (hb : Bound (axis 0) P E) :
    Level (dir 4 1) P m ∨
    ∃ (s : ℕ) (z : K), 1 ≤ s ∧ s ≤ 3 ∧ z ≠ 0 ∧ Level (dir s 1) P m ∧
      (faceCol (dir s 1) m P).rootMultiplicity z = E := by
  rcases h.short_root hm (p := 1) (by decide) (by decide) hp hb with h₁|⟨z,hz,he⟩
  · have h₂ := h.jump_four hm (p := 1) (by decide) (by decide) hp h₁
    rcases h.short_root hm (p := 2) (by decide) (by decide) h₂ hb with ht|⟨z,hz,he⟩
    · have h₃ := h.jump_four hm (p := 2) (by decide) (by decide) h₂ ht
      rcases h.short_root hm (p := 3) (by decide) (by decide) h₃ hb with ht'|⟨z,hz,he⟩
      · exact .inl (h.jump_four hm (p := 3) (by decide) (by decide) h₃ ht')
      exact .inr ⟨3,z,by decide,by decide,hz,h₃,he⟩
    exact .inr ⟨2,z,by decide,by decide,hz,h₂,he⟩
  exact .inr ⟨1,z,by decide,by decide,hz,hp,he⟩

end OuterWitness
end J2.Poles

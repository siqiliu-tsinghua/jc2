module

public import J2.Seven348.Common.Mono
public import J2.Local.Diagonal

/-! # Shearing to a capped representative -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z r J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}

theorem above (h : Pair P Q R f J) (hx : 0 < w 0) (hy : w 0 < w 1)
    (hp : Level w P 48) : ∃ z : K, PureRow w P 48 z := by
  by_contra hn
  obtain ⟨b,_,hb,_,he,_⟩ := first h hx (hx.trans hy) (by omega) hp hn
  have := le_mul_of_one_le_left (hx.trans hy).le (show (1:ℤ) ≤ b by omega)
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem slide (h : Pair P Q R f J) (hl : 0 < l) (hu : l ≤ 5) (z : K) :
    Pair (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q)
      (subst (x K) (shiftY l z) R) f J :=
  ⟨h.shear hl hu z,h.leftRoot,h.rightRoot⟩

theorem diagonal (h : Pair P Q R f J) :
    ∃ U V W, Pair U V W f J ∧ Level (dir 1 1) U 48 := by
  suffices ∀ l : ℕ, 1 ≤ l → l ≤ 5 → Level (dir 1 l) P 48 →
      ∃ U V W, Pair U V W f J ∧ Level (dir 1 1) U 48 from
    this 5 (by decide) le_rfl h.table.first
  intro l hl hu hp
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base =>
    have hv : Level (dir 1 1) P 48 := by simpa using hp
    exact ⟨_,_,_,h,hv⟩
  | succ r hr ih =>
    obtain ⟨z,hz⟩ := above h (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hf⟩ := hz.translate hp (by simp) (n := r+1) (by simp)
    have g := slide h (by omega) hu z
    refine ih g (by omega) (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro u t ha hb hc
    apply above g _ _ hc
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

theorem diagonal_root (h : Pair P Q R f J) (hp : Level (dir 1 1) P 48) :
    ∃ z : K, (faceCol (dir 1 1) 48 P).rootMultiplicity z = 48 ∨
      (faceCol (dir 1 1) 48 P).rootMultiplicity z = 40 := by
  by_cases hh : ∃ z : K, PureRow (dir 1 1) P 48 z
  · obtain ⟨z,hz⟩ := hh
    exact ⟨z,.inl (pure_order hz)⟩
  obtain ⟨b,z,_,_,he,hz,_⟩ := first h (by decide) (by decide) (by decide) hp hh
  norm_num at he hz
  exact ⟨z,.inr (by omega)⟩

theorem cap (h : Pair P Q R f J) (hm : Mass f n) :
    ∃ U V W, Pair U V W f J ∧ Bound (axis 0) U 8 ∧ Bound (axis 0) V 12 := by
  obtain ⟨U,V,W,g,hp⟩ := diagonal h
  obtain ⟨z,hz⟩ := diagonal_root g hp
  have hb : Bound (dir 1 1) U 48 := hp
  have ht := top_of_mem hb (guides g).2.vertex (by simp [wt_idx])
  have g' : Pair (J2.tilt z U) (J2.tilt z V) (J2.tilt z W) f J :=
    slide g (by decide : 0 < 1) (by decide) z
  obtain ⟨guide,order⟩ := guides g'
  have ht' := top_of_mem (hb.tilt (by decide) z) order.vertex (by simp [wt_idx])
  have he : (faceCol (dir 1 1) 48 (J2.tilt z U)).rootMultiplicity 0 =
      (faceCol (dir 1 1) 48 U).rootMultiplicity z := by
    rw [faceCol_tilt,order_comp (ht.faceCol_ne (by decide))
      (by rw [derivative_add,derivative_C]; simp)]
    simp
  have hu : Bound (axis 0) (J2.tilt z U) 8 := by
    rcases hz with hh|hh
    · exact mono g' hm ht' (he.trans hh)
    exact terminal (p := 1) g' hm (by decide) (by decide : 8*1+40 = 48) ht' (he.trans hh)
  exact ⟨_,_,_,g',hu,guide.right (by decide) (by decide) order.vertex (by decide)
    hu g'.table.monic.bound⟩

end J2.Seven348.Common

module

public import J2.Orbit363.Base

/-! # Excluding intermediate slopes on the fourfold grid -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}
variable [CharZero K] [IsAlgClosed K]

namespace Sheet
variable (h : Sheet P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem spaced (_hx : 0 < w 0) (hy : w 0 < w 1) (ht : w 1 < 3*w 0)
    (hn : n = 3 ∨ (n = 4 ∧ (w 1 = 2*w 0 ∨ 7*w 1 = 9*w 0))) :
    Gaps n (faceCol w L P) := by
  intro i j hi hj hij
  obtain ⟨p,hp,hi'⟩ := profile_hit (i := 1) hi
  obtain ⟨q,hq,hj'⟩ := profile_hit (i := 1) hj
  obtain ⟨hp,hp'⟩ := mem_face_iff.mp hp
  obtain ⟨hq,hq'⟩ := mem_face_iff.mp hq
  rw [wt_pair,hi'] at hp'
  rw [wt_pair,hj'] at hq'
  have ha := h.gridP _ hp
  have hb := h.gridP _ hq
  rw [hi'] at ha
  rw [hj'] at hb
  norm_num at ha hb
  have hd : w 0*4 ∣ (3*w 0-w 1)*((j:ℤ)-i) := by
    convert mul_dvd_mul (dvd_refl (w 0)) (dvd_add (dvd_sub hb ha)
      (dvd_mul_right 4 ((j:ℤ)-i))) using 1
    linear_combination hp'-hq'
  have hl := Int.le_of_dvd (mul_pos (sub_pos.mpr ht) (by omega : 0 < (j:ℤ)-i)) hd
  have hj' : 3 ≤ j-i := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (show (j:ℤ)-i ≤ 2 by omega) (sub_nonneg.mpr ht.le)
    omega
  rcases hn with rfl|⟨rfl,hk⟩
  · omega
  by_contra! hh
  rw [show (j:ℤ)-i = 3 by omega] at hd hl
  rcases hk with hk|hk
  · omega
  obtain ⟨m,hm⟩ := hd
  have h₁ : 1 < m := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ w 0*4)
    omega
  have := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ m by omega) (by omega : 0 ≤ w 0*4)
  omega

theorem middle (hx : 0 < w 0) (hy : w 0 < w 1) (ht : w 1 < 3*w 0)
    (hp : Level w P 66) : ∃ a, PureRow w P 66 a := by
  have ht' := top_of_mem hp h.orders.vertex (by simp [wt_idx])
  let g := faceCol w (↑(66:ℕ)*w 1) P
  have hg : g ≠ 0 := ht'.faceCol_ne hx.ne'
  have hd : g.natDegree = 66 := hp.faceCol_degree h.orders.vertex hx (hx.trans hy)
  have ho (u : K) : 22 ∣ g.rootMultiplicity u :=
    h.orders.orders (hx.trans hy) hx.ne' (by norm_num; omega) ht' u
  by_contra hh
  obtain ⟨_,z,hz,hl⟩ := outer_pole h.equation h.jn (c := 7) rfl h.orders.vertex
    (by decide) (by decide) hx (hx.trans hy) (by norm_num; omega) hp hh
  change 0 < g.rootMultiplicity z at hz
  have hm := Nat.le_of_dvd hz (ho z)
  have hg₃ : Gaps 3 g := h.spaced hx hy ht (.inl rfl)
  have hn : z ≠ 0 := by
    rintro rfl
    have hk : g.rootMultiplicity 0 < g.natDegree := lt_of_le_of_ne (order_le_degree _ _)
      (fun he => hh ⟨0,full_multiplicity hg hd (he.trans hd)⟩)
    obtain ⟨b,_,hb,hb'⟩ := hg₃.order_at_zero hg hk
    have := Nat.le_of_dvd hb (ho b)
    omega
  have hb := hg₃.order_bound hn
  have he : g.rootMultiplicity z = 22 := by omega
  change ↑(66:ℕ)*w 1-w 0*↑(22:ℕ) ∣ (w 0*↑(7:ℕ)-w 1)*↑(g.rootMultiplicity z) at hl
  rw [he] at hl
  norm_num at hl
  obtain ⟨m,hm'⟩ := hl
  have h₁ : 0 < m := pos_of_mul_pos_right (by omega : 0 < (66*w 1-w 0*22)*m) (by omega)
  have h₂ : m < 3 := lt_of_mul_lt_mul_left (by omega :
    (66*w 1-w 0*22)*m < (66*w 1-w 0*22)*3) (by omega)
  have h₃ : w 1 = 2*w 0 ∨ 7*w 1 = 9*w 0 := by
    interval_cases m <;> norm_num at hm' <;> omega
  have hi : Gaps 4 g := h.spaced hx hy ht (.inr ⟨rfl,h₃⟩)
  have := hi.order_bound hn
  omega

end Sheet

end J2.Orbit363
